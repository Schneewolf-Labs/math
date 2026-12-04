import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3802M : Machine 4 := unpackMachine4 729356677
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d30f0f3c03c4cf000c0c303cc0ff0
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333338fce00cfcf20f37c32fccbff2
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 857356677
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80f10c343cd30f0f3c00c0cf03fc0331
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccccce0f38fce3fcbff2fcc8cf2f3c80ce
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 1113356677
noncomputable def c3804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38033f3cbff2333830df0c8f3c00c0c3c03c7f32
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  decide +kernel
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 1177356677
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f38033ffcbcf20fc8ccefcc830df0c8f3c00c0c3c03c40f2
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 1241356677
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33f3bff23338033fcc830df0c8f3c00c0c3c03c7cf2
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 473396677
noncomputable def c3807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3f0c8cce03c403030f033d
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3807t⟩
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  decide +kernel
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 729396677
noncomputable def c3808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0c8ccef33833d3cf7c3c00c0c3c03c7f3d
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3808t⟩
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  decide +kernel
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 857396677
noncomputable def c3809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3333bc32f03bcce3cf7c3d0cf40f100c0c3c30f7f3d
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3809t⟩
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  decide +kernel
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 1049396677
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3233380f100c0c3c0ff033d
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 89436677
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320cf43fd03c43fc0cc403d3cf0c3c0cf0ff000c0cf000f00fc
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c30f380ce3338fce3038ff2ffc8cf23ccbf32f3c8f0e
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 153436677
noncomputable def c3812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf2333803d0cf4f3c00c0c3c03c7c32
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  decide +kernel
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 217436677
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40fd00c433103c4ff030f0f3000c0c3033c0f3c
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c333383ce3f3800e0c3bcf2f0cbf32ffc80ce
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 409436677
noncomputable def c3814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf233380f10cf4c3c00c03303cf3c32
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3814t⟩
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  decide +kernel
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 473436677
noncomputable def c3815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4c3c00c0cf03fc0f3c
noncomputable def c3815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfce030fff2f0cbf32f3c8cce
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tl.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tr.values = true := by
  decide +kernel
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 537436677
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33338fce0fc80f2f3cbff20cc833df0c8f3c00c0c3c03c7f32
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 601436677
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33f3bff23338003fcc833df0c8f3c00c0c3c03c7cf2
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 729436677
noncomputable def c3818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380f3f3cbff2333833df0c8f3c00c0c3c03c7f32
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3818t⟩
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  decide +kernel
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 857436677
noncomputable def c3819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c803d0cf4f3c00c0c3c03c7f32
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3819t⟩
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  decide +kernel
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 1177436677
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cfff2f3c83f2333833df0c8f3c00c0c3c03c7f32
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 1241436677
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccef3cbff23f3833df0c8f3c00c0c3c03c7f32
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 1311684677
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff038cce3fc7ff1f0cbcce
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 2591684677
noncomputable def c3823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x333830f03c403030f3c32
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3823t⟩
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  decide +kernel
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 3871684677
noncomputable def c3824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2333bc3200c0c3c03c40f2
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  decide +kernel
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 5535684677
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3f3bff233380c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 5855684677
noncomputable def c3826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f33380f303c403030f3c32
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  decide +kernel
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 6239684677
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30fc0cc0f3f038ccef33b0f3
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 7711684677
noncomputable def c3828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3fcf2ffc8cce03c7c3200c0c3c3cf3f32
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  decide +kernel
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 8991700677
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0fc400d0cc4ffc00c40f13cf0ff030f0f3000c0c3033c0cfc
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0fff3bcce3f38c0ffc3bff2f03bf320f37c32f3c8cce
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 8991716677
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce003fff2fccbcf233380cd00c40f130f003030c0f303cf3c32
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 8991732677
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f3bcf2f0cbf32ffc80f13cf00313cc003030c033030f00cd
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 8991740677
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cf000c0c303cc0ff0
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fffc8cce3f3bf3203343cdf0cbcf2
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 8991748677
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f10334c3c00c0c303cc0f3c
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f383f2fcc80f2f3cbff2
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 8991772677
noncomputable def c3834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fcef3cbc32fccbff203c4f3c00c4f3000c0c3030f00fd
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  decide +kernel
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 8991780677
noncomputable def c3835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c3835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40f1f3c7ff1f0c4f31fff003130c7f31
noncomputable def c3835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3835tll c3835tlr
noncomputable def c3835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffcbffdf0cbf3233f7cfd3cf7f3d03f4ffd
noncomputable def c3835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3f3bfcefc38ccef338c0f
noncomputable def c3835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3835trl c3835trr
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3835t⟩
theorem c3835tll_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tll.values = true := by
  decide +kernel
theorem c3835tlr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tlr.values = true := by
  decide +kernel
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3835tll c3835tlr (by decide +kernel) c3835tll_closed c3835tlr_closed
theorem c3835trl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835trl.values = true := by
  decide +kernel
theorem c3835trr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835trr.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3835trl c3835trr (by decide +kernel) c3835trl_closed c3835trr_closed
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 8991788677
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f103f4c3c00c0c303cc0f3c
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfce003cf0ef3cbff23038cce
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 8991812677
noncomputable def c3837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f403133f0ffc03c43f030f0f3000c0c3003c0f3c
noncomputable def c3837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3ffcef338fce303fc0efc3bcf2f0cbf32ffc8cce
noncomputable def c3837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3837tl c3837tr
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837tl_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tl.values = true := by
  decide +kernel
theorem c3837tr_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837tr.values = true := by
  decide +kernel
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3837tl c3837tr (by decide +kernel) c3837tl_closed c3837tr_closed
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 8991820677
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd00c40f10fc4f3c33f0f3000c0c3030f0ffc
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f3f3bfce303ff0e333bff2fccbcf2f03bcce
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 8991828677
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f383f2fccbcf2ffc80fd00c40f130f003030c0f303cf3c32
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 10271684677
noncomputable def c3840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830fffcbcf20fc8ccefcc8032f0c8f3c00c0c3c03c40f2
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  decide +kernel
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 11935684677
noncomputable def c3841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fffc8cce3f3bc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  decide +kernel
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 12575684677
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c033003cc0ff338fcef03bf0e333bfce
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 12639684677
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30fffc8cce3f3bc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 14111700677
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333833f03343cdf0c803103c4cf000c0c3030f000d
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 14111716677
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c8cce0cfc0f100c0cf030f03cd
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 14111732677
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fcef3cbc32fccbff203c4c3c3cf0cf000c03303fc03cd
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 14111740677
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3cdf0c8cce30f033100c0cf03fc00f1
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 14111748677
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10f34c3c00c0cf03fc0f3c
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f383f2fcc80f2f3cbff2
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 14111772677
noncomputable def c3849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cfcf3f00f1f3c0c3c00c3c3033c3c3c
noncomputable def c3849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff038cce3ff7ffdf0cbcce
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tl.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tr.values = true := by
  decide +kernel
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 14111780677
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c3c
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cffc320ff4ffdfff4cce
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 14111788677
noncomputable def c3851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3233380f100c0cf030f03fd
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  decide +kernel
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 14111796677
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c3c00c0cf0f3c3c3c
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff0c8ccef338f3f
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 14111812677
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff00f130f0cfc0ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f3bfce30ffc0e3338ffd33f43fdf0cbcce
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 14111820677
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4c3c33f0ffcf3c0ff000c3c3033c3ff0
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33ff038cce0ff4ffdf0cbcce
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 14111828677
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc320fc8cce30f00f100c0cf03fc03fd
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 15391684677
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f333bcce0cfccf1f3c7c3c00c0c3c03c7c32
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 16799684677
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbc3233cbcf23ff00f100c0c3c33f03f1
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f0f38fcef038ccef33bfce
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 17055684677
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383033338ff2ffc83ce33cbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 17439684677
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8ff23fc7c3233cbffc03c7c3c00c0c3cf3f0cf1
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcfceff3bccef038cce0f38333
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 17695684677
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf20fc7c32fcc8cfc3ff0c3c00c00f03cf00f1
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3833330ffcce0f3bf0effcbc0e3338fce
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 17759684677
noncomputable def c3861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338ff2ffc83ce33cbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  decide +kernel
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 18335684677
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3233c8f3c00c0c3c0cf00f1
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0cfceffc8cce0f38303
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 18655684677
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cffc32333bc3c00c0c3c03c7cce
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 18975684677
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce33cc0f100c0c3c0ff3c32
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 20511684677
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf203c43f1f0c80fc33f0c3c00c00f03cf0ffc
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3803f30fcccef338f0e303bc0efc38fce
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 21791684677
noncomputable def c3866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cffcf2ffc8cce03c7c3200c0c3c3cf3f32
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3866t⟩
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  decide +kernel
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 23071684677
noncomputable def c3867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0cffff2f3c83f2333bc32fcc8f3c00c0c3c03c40f2
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  decide +kernel
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 24735684677
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcccef3cbff23f380f1f0c8c3c00c03303cf3f32
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 25055684677
noncomputable def c3869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc33fffc8cce3f3bc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3869t⟩
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  decide +kernel
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 25375684677
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff20fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f330fc33f3f3bfcefc38ccef3380f3
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 25439684677
noncomputable def c3871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc83f1f0cbf3233f0ffc00c0c3c3cf00f1
noncomputable def c3871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f330fc33f3f3bfcefc38ccef3380f3
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3871t⟩
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  decide +kernel
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 553316677
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00fc3203f8cfe3037c0d00c0c3c03c4c32
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 7721356677
noncomputable def c3873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0c80fe33f8c0df034c3c00c003c03c4c32
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3873t⟩
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  decide +kernel
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 10281356677
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdf034f3103c7f0d3cf3ff030f3f3000c3c30f3c0c31
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f3ff803e33f8c0f0fc80f2f3cbc32ff34032fccbff2
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 15401356677
noncomputable def c3875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c3875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef337c3233f8c3f
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tl.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tr.values = true := by
  decide +kernel
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 20521356677
noncomputable def c3876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c3876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3876tll c3876tlr
noncomputable def c3876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c3876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffefcf8cfef3f8c3f
noncomputable def c3876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3876trl c3876trr
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3876t⟩
theorem c3876tll_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tll.values = true := by
  decide +kernel
theorem c3876tlr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tlr.values = true := by
  decide +kernel
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3876tll c3876tlr (by decide +kernel) c3876tll_closed c3876tlr_closed
theorem c3876trl_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876trl.values = true := by
  decide +kernel
theorem c3876trr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876trr.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3876trl c3876trr (by decide +kernel) c3876trl_closed c3876trr_closed
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 3881436677
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f4c3100c3c3030f00f1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc33cccf0f3ccfe00fb03e03f80cf
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 7721436677
noncomputable def c3878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f4f3c03c4c3c00c03300cf3c3d
noncomputable def c3878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3fe3ff8ccf3fcbff2fcc8cf2f3c8cfe
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3878t⟩
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tl.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tr.values = true := by
  decide +kernel
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 10281436677
noncomputable def c3879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3f8ccffcf833e3cf8cfef0f4cf1f3c7c3c00c0c3c03c7c32
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3879t⟩
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  decide +kernel
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 16681436677
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 20521436677
noncomputable def c3881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3233f80f100c0c3c0ff3c3d
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3881t⟩
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  decide +kernel
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 2607732677
noncomputable def c3882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6c14acd0015b052b3400004336794001aa52b340056a94acd0000a0001230002ab3648c00000000601b4280001800000acd86000002b36794
noncomputable def c3882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x368a529594002a959b3500010566cd40028e19b3500019b0ca04ada0003815015a01c3340ada00002810000000ca040002959b35
noncomputable def c3882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759554768) c3882tll c3882tlr
noncomputable def c3882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10ccdaf800280076a6000aaccda980002b336be2b6838295940da007056503690529594ada414a565036838295940548000382
noncomputable def c3882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a386693c056a959a4f001b056693c056c159a4f001e38667680568000a1f001ea566768054c1599da001f0566768006a959a4f
noncomputable def c3882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22726154714) c3882trl c3882trr
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745756992869) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70cc15952b2acd80380e0a8294a5280018000), (unpackWindows 5 3 5 0x15b4015a00340028000), c3882t⟩
theorem c3882tll_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tll.values = true := by
  decide +kernel
theorem c3882tlr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tlr.values = true := by
  decide +kernel
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759554768) c3882tll c3882tlr (by decide +kernel) c3882tll_closed c3882tlr_closed
theorem c3882trl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882trl.values = true := by
  decide +kernel
theorem c3882trr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882trr.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22726154714) c3882trl c3882trr (by decide +kernel) c3882trl_closed c3882trr_closed
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745756992869) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 2607748677
noncomputable def c3883t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3f3cfe3c03f30fe3ccc830fe0f3fbc0cd003c7c0f1cc0f00030cc0c0303cf00c4f032
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3883t⟩
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883t.values = true := by
  decide +kernel
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 2607812677
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f40ffcf00c400f13cfc0fff0000c330303c3c0303c
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c03cf0cf3c0c830fe0cff7cffd0fff433fe
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 2607828677
noncomputable def c3885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0cb0fdcff4cf2c0f40f1c3c4c3c00c0c30c0c40fd
noncomputable def c3885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffffbc0ff33c3fecff8cfe3fcbff2f3f8ffe
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3885t⟩
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tl.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tr.values = true := by
  decide +kernel
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 9007732677
noncomputable def c3886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c80fe33f800d3034c3c00c003c03c4c32
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3886t⟩
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  decide +kernel
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 11951684677
noncomputable def c3887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc3200c0c3c03c4cfe
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3887t⟩
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  decide +kernel
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 12591684677
noncomputable def c3888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333fbcfef0cfc3203c43f133f003003c0c3cf3f3c3e
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3888t⟩
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  decide +kernel
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 12655684677
noncomputable def c3889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc3200c0c3c03c4cfe
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  decide +kernel
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 14127732677
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f3c03c4ccdf0f033c00c3c3030f0f3c
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0fccfff3f83fe33cbcf233f8ffe
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 14127812677
noncomputable def c3891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3233f7cfd33f8ffcfff0c3c00c3c300ff00f1
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3891t⟩
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  decide +kernel
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 14127820677
noncomputable def c3892tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xac67500f798ecac675cef2b8ec2c67500f798ecac6755ef2b8ec0000500f798bc2c6755ef2b8ec2c675cef2b8ec000055ef2b8bc2c6750000048cac6750000048c9d5b7000001800000000000180015b700000180000050000048c00005cef2b8bc
noncomputable def c3892tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2c675de7795c5ac675de7795c5ac675caf795c500005caf795c52c675caf795c500005de7795c52c6750007bcb50000000f79795000050007bcb5000005ef2b79500000de56f281000001ef2f28100000cef2b795ac6750007bcb5
noncomputable def c3892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c3892tll c3892tlr
noncomputable def c3892trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x2c675000076a68cea90000038200005000076a68cead00003ddd9d63300f79dd5000ad00003ddd000a9000003829d633cef2bdd59d6335ef2bdd501633cef2bdd58ceb11ef3bccd8ceb1de57bccd000b11ef3bccd016335ef2bdd50163300f79dd5
noncomputable def c3892trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x163300003aef9d63300003aef016331ef3bae701633de57bae79d633de57bae79d6331ef3bae7000ad00000b9f000b10007b9e68ceb10007b9e6000b1de7799ae000b1caf799ae8ceb1caf799ae8ceb1de7799ae8cead00000b9f
noncomputable def c3892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3032955580610214) c3892trl c3892trr
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 763939503309) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x1ef3bde57b0007bde779caf7900f79cef2b5ef2b0000300000), (unpackWindows 10 4 5 0xac6752c6759d633016338ceb1000b18cead000ad0000500000), c3892t⟩
theorem c3892tll_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892tll.values = true := by
  decide +kernel
theorem c3892tlr_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892tlr.values = true := by
  decide +kernel
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c3892tll c3892tlr (by decide +kernel) c3892tll_closed c3892tlr_closed
theorem c3892trl_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892trl.values = true := by
  decide +kernel
theorem c3892trr_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892trr.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3032955580610214) c3892trl c3892trr (by decide +kernel) c3892trl_closed c3892trr_closed
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 3) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 763939503309) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 14127828677
noncomputable def c3893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcffef3f83fefffbc3233f7cfdf0f0030f0c0c3c03c4cfe
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3893t⟩
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  decide +kernel
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 15407732677
noncomputable def c3894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c3894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc3f33fbcfef0c8cf2f3c83fe
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3894t⟩
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tl.values = true := by
  decide +kernel
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tr.values = true := by
  decide +kernel
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 15407756677
noncomputable def c3895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c3c3030f3c31
noncomputable def c3895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfef337c3233fbc3f
noncomputable def c3895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3895tl c3895tr
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3895t⟩
theorem c3895tl_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tl.values = true := by
  decide +kernel
theorem c3895tr_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tr.values = true := by
  decide +kernel
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3895tl c3895tr (by decide +kernel) c3895tl_closed c3895tr_closed
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 15407812677
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 15407820677
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fdfc3f7f03d3c3f433fd003c43ffcfc0c4303c000c3f0300cff00ff1
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3fff8f03ffc3fc30fe3c3fbfffd0fff4fffd3c0c8f3fe
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 2) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 2) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 2) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 15407828677
noncomputable def c3898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c3898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3898t⟩
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tl.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tr.values = true := by
  decide +kernel
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 15407836677
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 21103684677
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3fbc3e33fbc03f0cbcfc03c40fc00c0c3c33f0c3e
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 21743684677
noncomputable def c3901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3901t⟩
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  decide +kernel
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 21807732677
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20f34fcdf0c8f3c03c4c3c00c03300cf0ccd
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0ff8ffe3fcbff233fbc3f
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 21807756677
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8fcdf0c80f100c0c3c3cf0ccd
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffc8cfe3ff833f
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 21807812677
noncomputable def c3904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f80f100c0c3c0ff0cfd
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  decide +kernel
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 21807820677
noncomputable def c3905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff40ffd3c3f403fd0cff400f103fc433fc000c0303c0fff030fd
noncomputable def c3905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffcf03ffc0fff0ff3c3f8f3fe3fff4f0320c3f8fffe
noncomputable def c3905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3905tl c3905tr
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3905t⟩
theorem c3905tl_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tl.values = true := by
  decide +kernel
theorem c3905tr_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905tr.values = true := by
  decide +kernel
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 2) c3905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3905tl c3905tr (by decide +kernel) c3905tl_closed c3905tr_closed
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 24751684677
noncomputable def c3906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8f3c00c033030f00f1
noncomputable def c3906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3ff83c3f0fccff
noncomputable def c3906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3906tl c3906tr
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906tl_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tl.values = true := by
  decide +kernel
theorem c3906tr_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tr.values = true := by
  decide +kernel
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3906tl c3906tr (by decide +kernel) c3906tl_closed c3906tr_closed
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 25071684677
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf03f3c3f8f3fe3fff800f13c0c833fc000c0303c0fff030fe
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 2) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 25391684677
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3fbffef0cccff
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 25455684677
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff80ff30c3f8f0fe3cff800f103fc433fc000c0303c0fff0f032
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 54084677
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8cfe0ff003030f00f1
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 249356677
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c83f233f83cd00c0c3c03c7c32
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 441356677
noncomputable def c3912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8303f3cbff233f83cdf0c8f3c00c0c3c03c7f32
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3912t⟩
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  decide +kernel
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 505356677
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfe3ffbcf2f0cbf32ffc80cd00c40f130f003030c0f303cf03cd
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 569356677
noncomputable def c3914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333f8ffe0fc80f2f3cbff2f0c83cd00c8f3c00c0c3c03c7f32
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  decide +kernel
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 633356677
noncomputable def c3915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0ccfef3cbff23ff83cdf0c8f3c00c0c3c03c7f32
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3915t⟩
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  decide +kernel
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 761356677
noncomputable def c3916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f37c3233f8c3c00c0cf03fc00f1
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  decide +kernel
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 1145356677
noncomputable def c3917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8333f3cbff233f83cdf0c8f3c00c0c3c03c7f32
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  decide +kernel
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 1209356677
noncomputable def c3918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff8333ffcbcf20fc8cfefcc83cdf0c8f3c00c0c3c03c40f2
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  decide +kernel
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 1273356677
noncomputable def c3919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ffbff233f8333fcc83cdf0c8f3c00c0c3c03c7cf2
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  decide +kernel
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 121436677
noncomputable def c3920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c3f0c8c3e33f80f103f40fc00c0c3c0ff03fd
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  decide +kernel
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 185436677
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3233f80fd00c0c3c03c43fd
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 441436677
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0fff2fccbcf233f80f10ff4c3c00c03303cf3c32
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 505436677
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fdf0c8cfe30f033100c0cf03fc00f1
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 569436677
noncomputable def c3924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f8ffe0fc80f2f3cbff20cc83fdf0c8f3c00c0c3c03c7f32
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  decide +kernel
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 633436677
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33ffbff233f8003fcc83fdf0c8f3c00c0c3c03c7cf2
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 889436677
noncomputable def c3926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83fd00c0c3c03c7c32
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  decide +kernel
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 1209436677
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f233f83fd00c0c3c03c7c32
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 1273436677
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c8cfe03c403030f03fd
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 1727684677
noncomputable def c3929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c320ff00f1f0c833c3cf003c00c033030f00fc
noncomputable def c3929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8ffe0f0cf3e03fbff2f3c8ff230f8cfe
noncomputable def c3929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3929tl c3929tr
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929tl_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tl.values = true := by
  decide +kernel
theorem c3929tr_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tr.values = true := by
  decide +kernel
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3929tl c3929tr (by decide +kernel) c3929tl_closed c3929tr_closed
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 2367684677
noncomputable def c3930tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x176c000eb9dcded8c000079d4000ac000eb9dc0158c000079d4db18c000009c4001cc000009c42ed8c000079d40000001d7dcb82ef6c01d7dcb0def6c01d7dcb0000ac01d7dcb00000000000180000050000048c0000e000079ac0176c01d7dcb02b18c000009c4
noncomputable def c3930tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x6319300000382def7b3afb9db1000a9000003820177b3afb9db1000053afb9db1000bb3afb9db12ef7b3afb9db100000000032812ef7b01d7d4e4def7b01d7d4e4000bb01d7d4e4def6c000eb9dc0000501d7d4e40177b01d7d4e4000003afb9281
noncomputable def c3930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 826197089892828) c3930tll c3930tlr
noncomputable def c3930trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x501d77627def69000ebbf600000000eb71701769000ebbf6001cc000075ce000a9000ebbf62ef69000ebbf62b18c000075ce2ed9300007aaeded9300007aae00005000075a62b1930000089edb1930000089e001d30000089e0159300007aaedb18c000075ce
noncomputable def c3930trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xdef6c000f564f0176c000f564f2ef6c000f564f0000e0001164f2ed8c0001164fded8c0001164f000ac000f564f0000e000ebeb32ed8c000ebeb3ded8c000ebeb3def7b01d776270177b01d776272ef7b01d776270158c000ebeb30158c0001164f
noncomputable def c3930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 803189782055) c3930trl c3930trr
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 63303522976642) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x1d7d000eb0000700000), (unpackWindows 17 4 5 0xdef7b2ef7b0177b000bb0000edef6c2ef6c0176c001ccded8c2ed8cdb18c2b18c0158c000ac0000500000), c3930t⟩
theorem c3930tll_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930tll.values = true := by
  decide +kernel
theorem c3930tlr_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930tlr.values = true := by
  decide +kernel
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 826197089892828) c3930tll c3930tlr (by decide +kernel) c3930tll_closed c3930tlr_closed
theorem c3930trl_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930trl.values = true := by
  decide +kernel
theorem c3930trr_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930trr.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 803189782055) c3930trl c3930trr (by decide +kernel) c3930trl_closed c3930trr_closed
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 3) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 63303522976642) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 2431684677
noncomputable def c3931tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff3f3fcf03f033fcccff000fcc03f3003c000c0003c0c0f0c0fc
noncomputable def c3931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0cb3ff13ffc7fff133fc7cff1c03c40ff1c3fc43ff1
noncomputable def c3931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3931tll c3931tlr
noncomputable def c3931trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f3f0fcff0fe00fcf03f30c3fb30fecc0f800fec03f8f0fe
noncomputable def c3931trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc3cf0cf3f33cf00f3f03cfc033cc0cff033cc3cf
noncomputable def c3931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c3931trl c3931trr
noncomputable def c3931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3931tl c3931tr
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3931t⟩
theorem c3931tll_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tll.values = true := by
  decide +kernel
theorem c3931tlr_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tlr.values = true := by
  decide +kernel
theorem c3931tl_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3931tll c3931tlr (by decide +kernel) c3931tll_closed c3931tlr_closed
theorem c3931trl_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931trl.values = true := by
  decide +kernel
theorem c3931trr_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931trr.values = true := by
  decide +kernel
theorem c3931tr_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c3931trl c3931trr (by decide +kernel) c3931trl_closed c3931trr_closed
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 2) c3931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3931tl c3931tr (by decide +kernel) c3931tl_closed c3931tr_closed
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 2623700677
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0cdf0c8cfe00c40f100c0c3030f000d
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 2623716677
noncomputable def c3933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3233f800f00c40f100c0c3030f00cd
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  decide +kernel
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 2623732677
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbf32f3c8cfe0f340f10334c3c00c03303cf3c32
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 2623740677
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f3c0cd0f37c3230f033100c0cf03fc00f1
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 2623748677
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83f203cbcf2ffc83320f37c3203c403030f0f3c0337f32
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 2623772677
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c8cfe03c403030f00fd
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 2623780677
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030f00f1
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfe33f7cfdf0cbcfe
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 2623796677
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3ccfec3f7c32303c0f1c3c4c3c00c0c30c0c40fd
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 2623812677
noncomputable def c3940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4ffc03c43f13fc0c3c00c0cf00fc0cfc
noncomputable def c3940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe333c3cff0f8cfe0ff73fdf0cbcfe
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3940t⟩
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tl.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tr.values = true := by
  decide +kernel
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 2623820677
noncomputable def c3941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff0f8cfe03f70fdf0cbcfe
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3941t⟩
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  decide +kernel
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  decide +kernel
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 2623828677
noncomputable def c3942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c83f233f80fd00c0c3c03c43fd
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3942t⟩
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  decide +kernel
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 4287684677
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff83c333fbff203f83fefcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 4927684677
noncomputable def c3944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7c32c0f83fc3ff0c3c00c03f033f00f1
noncomputable def c3944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333cffefff83fe33fbcfecff8cf3
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3944t⟩
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tl.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tr.values = true := by
  decide +kernel
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 5567684677
noncomputable def c3945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c0c3c03c4cfe
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  decide +kernel
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 6207684677
noncomputable def c3946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0cb3f1c3c43f13fc4cfcf3f30f000c00f030f00f1
noncomputable def c3946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c03333fbcfe003f0cf
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3946t⟩
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tl.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tr.values = true := by
  decide +kernel
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 6271684677
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033fc3200c0c3c03c4cfe
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 7743684677
noncomputable def c3948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83cff3cbff233f80f1f0c8c3c00c03303cf3f32
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3948t⟩
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  decide +kernel
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 9023692677
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80cf30f83cdf0c8cfe0cc40fc0ff0ff000c0cf030f00f1
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 9023700677
noncomputable def c3950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83cf0f3400d0337c320cc4c3c00c4cf000c0c303fc00f1
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3950t⟩
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  decide +kernel
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 9023716677
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3cdf0c8cfe30f033100c0cf03fc00f1
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 9023732677
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ffbcf2f0cbf32ffc80f13cf03313fc00300cc0cf030f03cd
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 9023740677
noncomputable def c3953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3cdf0c8cfe30f033100c0cf03fc00f1
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3953t⟩
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  decide +kernel
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 9023748677
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cc40f10f34c3c00c0cf03fc0f3c
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff83f2fcc80f2f3cbff2
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 9023772677
noncomputable def c3955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3ff033103c4c3c00c0cf03fc0cfc
noncomputable def c3955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fcfef0cbc3e33fbffe
noncomputable def c3955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3955tl c3955tr
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955tl_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tl.values = true := by
  decide +kernel
theorem c3955tr_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tr.values = true := by
  decide +kernel
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3955tl c3955tr (by decide +kernel) c3955tl_closed c3955tr_closed
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 9023780677
noncomputable def c3956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3c3cf3f0ff000c3c3033c0c3c
noncomputable def c3956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7ff1f0f7cf10cc40f133c4ff1
noncomputable def c3956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c3956tll c3956tlr
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff3fbffef33fc3efff7c320ff7f3d33f7cfd3ff4cfe
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3956t⟩
theorem c3956tll_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tll.values = true := by
  decide +kernel
theorem c3956tlr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tlr.values = true := by
  decide +kernel
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c3956tll c3956tlr (by decide +kernel) c3956tll_closed c3956tlr_closed
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 9023788677
noncomputable def c3957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3c3fdf0c8cfe30f033100c0cf03fc00f1
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3957t⟩
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  decide +kernel
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 9023812677
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10cf433133f0ffc03c4ff030f0cf000c00f00fc0f3c
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3fffef3f8ffe333fc3efcfbcf2f0cbf32ffc8cfe
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 9023820677
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf43fd0cc40f10fc4f3c33f0ff000c0cf030f0ffc
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3ffbffe333ff3e33fbff2fccbcf2f0fbcfe
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 9023828677
noncomputable def c3960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f3c3fdf0c83f230f033100c0cf03fc00f1
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  decide +kernel
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 10303684677
noncomputable def c3961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbcf20fc8cfefccbc320cc8f3c00c0c3c03c40f2
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  decide +kernel
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 11967684677
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cfffc8cfe3ffbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 12607684677
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff20fc7c32fcc8cfc3ff0c3c00c00f03cf00f1
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3330c3cccf3ffbffefcf8cfef3f8033
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 12671684677
noncomputable def c3964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3cfffc8cfe3ffbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3964t⟩
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  decide +kernel
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 14143684677
noncomputable def c3965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0cbcfc03c7c3c00c0c3c33f3c3e
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3965t⟩
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  decide +kernel
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 15423700677
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33f83ff33340cdc337c3200340f1c3c4c3c00c0c3000c700d
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 15423716677
noncomputable def c3967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fff0c8cfec0fc0f1c3c4c3c00c3c3030c4ccd
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3967t⟩
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  decide +kernel
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 15423740677
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff233f8ffef0cbf3233343cd3f37cf2
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 15423756677
noncomputable def c3969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c3cf0f0cf1
noncomputable def c3969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f33fbcfe0cfff3f
noncomputable def c3969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3969tl c3969tr
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3969t⟩
theorem c3969tl_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tl.values = true := by
  decide +kernel
theorem c3969tr_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969tr.values = true := by
  decide +kernel
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3969tl c3969tr (by decide +kernel) c3969tl_closed c3969tr_closed
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 15423772677
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3c00c0c3c03c7c32
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 15423780677
noncomputable def c3971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3233f83ff33f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3971t⟩
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  decide +kernel
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 15423788677
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0c8cfdf3f40f100c0c3cf0f7c3e
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 15423796677
noncomputable def c3973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3973t⟩
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  decide +kernel
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 15423812677
noncomputable def c3974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3233f80f100c0c3c0ff0cfd
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3974t⟩
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  decide +kernel
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 15423820677
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3ff00f100c0c3c33f03f1
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0ffccfefff7c32f0fbcfe
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 15423836677
noncomputable def c3976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8cfe03c403030f0cfd
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  decide +kernel
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 16703684677
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f83ff03c403030f3c32
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 18367684677
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3fbc3233fbc3c00c0c3c03c7c03
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 19007684677
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fccfef0cbc3ef3f003030f0cfc03c7cfe
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 20543684677
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4ffc03c4cfc00c03f030f03fc
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 21823692677
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc43cd33f03fc00c0c3c03f0ffc
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
