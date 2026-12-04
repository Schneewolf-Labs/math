import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3793M : Machine 4 := unpackMachine4 15554295497
noncomputable def c3793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccffffcb3f23fc8c03c0cb0f1f037c3c00c0c3c03c43f2
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3793t⟩
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  decide +kernel
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 15618295497
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff000cff2ffcb0030fcb0f1f037c3c00c0c3c03c73f2
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 15746295497
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc0303c403030f3c0d
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 15810295497
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333ffc0d0fc8c0303c400d00c003c30f0c0d
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 16066295497
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fccf3f3cc3f23337ccdf0cc0f13cf3f3cf0f0030f0c0c3c0cf3c0d
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 16194295497
noncomputable def c3798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0cc0f100c0c3cf0f3c0d
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3798t⟩
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  decide +kernel
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 16258295497
noncomputable def c3799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc0f100c0c3cf0f3c0d
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3799t⟩
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  decide +kernel
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 16450295497
noncomputable def c3800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f37c0dfc34ccd0cf0f3c00c033030f00f1
noncomputable def c3800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff3ffcccfffccccf3ff343f2f0cfcf3
noncomputable def c3800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3800tl c3800tr
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800tl_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tl.values = true := by
  decide +kernel
theorem c3800tr_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800tr.values = true := by
  decide +kernel
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3800tl c3800tr (by decide +kernel) c3800tl_closed c3800tr_closed
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 16578295497
noncomputable def c3801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3303c403030f3c0d
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3801t⟩
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  decide +kernel
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 15362295537
noncomputable def c3802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffff37f0df3343f20fc40fc03c4c3c00c03f03cf3c0d
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3802t⟩
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  decide +kernel
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 15362295557
noncomputable def c3803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfffc340cd0fc80f100c033030f3c0d
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  decide +kernel
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 15426295597
noncomputable def c3804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2030c0ff03c4c0d00c003c30f3c0d
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  decide +kernel
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 15490295597
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33ffc0d0fc80c303c400d00c003c30f0c0d
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 15746295597
noncomputable def c3806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fc3f23c37f0d030c0f1303403c00c033030f3c0d
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  decide +kernel
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 15938295597
noncomputable def c3807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fccff0c0c3f2000c0c33c34c0df034c3c00c003c03c7f0d
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3807t⟩
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  decide +kernel
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 16066295597
noncomputable def c3808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203cc0ff03c4c0d00c003c30f3c0d
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3808t⟩
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  decide +kernel
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 16130295597
noncomputable def c3809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203cc0ff03c4c0d00c003c30f3c0d
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3809t⟩
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  decide +kernel
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 16386295597
noncomputable def c3810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034c3c00c03f000f0f3c
noncomputable def c3810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3f2fc37ccdff340f3
noncomputable def c3810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3810tl c3810tr
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810tl_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tl.values = true := by
  decide +kernel
theorem c3810tr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tr.values = true := by
  decide +kernel
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3810tl c3810tr (by decide +kernel) c3810tl_closed c3810tr_closed
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 16450295597
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0343f13034f3c00c003c30f00f1
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3f2fc37ccdff340f3
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 16514295597
noncomputable def c3812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203cc0ff03c4c0d00c003c30f3c0d
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  decide +kernel
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 16578295597
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df034f3c00c003c30f00f1
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc0f3f337fcd0fc83f3
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 15435903217
noncomputable def c3814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c703100c303000c4c31
noncomputable def c3814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cbc0d003700d3034032
noncomputable def c3814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3814tll c3814tlr
noncomputable def c3814trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333800ecfc8ff2ffcb00e
noncomputable def c3814trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cf38fceff38c3f
noncomputable def c3814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3814trl c3814trr
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3814t⟩
theorem c3814tll_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tll.values = true := by
  decide +kernel
theorem c3814tlr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tlr.values = true := by
  decide +kernel
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3814tll c3814tlr (by decide +kernel) c3814tll_closed c3814tlr_closed
theorem c3814trl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814trl.values = true := by
  decide +kernel
theorem c3814trr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814trr.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3814trl c3814trr (by decide +kernel) c3814trl_closed c3814trr_closed
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 16075903217
noncomputable def c3815tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x77620de61b390078837986ce4e5620de61b390000002a06075588e0037981d7623800de607623870000de25007440000283400000000c50100000a8181404e557000003000000000000c00e1c9000003003953400001404788e0037981d
noncomputable def c3815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x206051c08e56200000e165623800001c09d751003793610074402a04d840000003147021dd4400de4d85d88e0037985588e5400037974788e0037985575d8837986ce400070002a0455623800de6155575100379361
noncomputable def c3815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 377553628306233) c3815tll c3815tlr
noncomputable def c3815trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1de61b762a23957986dd8a76238000355e9d76200378e4e0078802a03938788e000295821dd8800de3939d75d0de4e2460001ca8138918775d0de4e2460077437938918e55d0de4e24655d7437938919576200378e4e
noncomputable def c3815trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x55d74379845bdd75d0de6116f39574379845be23950000172b00774379845bc775d0de6116f0001c0003445e23870000090388e540000343d575d7986dd8a39575e61b7628775d7986dd8a75d75e61b762800072a061117
noncomputable def c3815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2050738281866) c3815trl c3815trr
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 602072810611254) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x2a000378a8180de60000a0000c0000), (unpackWindows 17 3 6 0x1d76255d8877623958801e275d75575d1dd74e55d00776239576239588e1e23a23870001c0000), c3815t⟩
theorem c3815tll_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tll.values = true := by
  decide +kernel
theorem c3815tlr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tlr.values = true := by
  decide +kernel
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 377553628306233) c3815tll c3815tlr (by decide +kernel) c3815tll_closed c3815tlr_closed
theorem c3815trl_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815trl.values = true := by
  decide +kernel
theorem c3815trr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815trr.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2050738281866) c3815trl c3815trr (by decide +kernel) c3815trl_closed c3815trr_closed
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 602072810611254) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 15381503277
noncomputable def c3816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc3f2f0340f233380f1003403100c030cf0c4c0d
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  decide +kernel
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 15381503477
noncomputable def c3817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0c40f10037f3c00c033c3cf0031
noncomputable def c3817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff338c3ff0fc3f203c8cf2f3c8cce
noncomputable def c3817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3817tl c3817tr
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3817t⟩
theorem c3817tl_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817tl.values = true := by
  decide +kernel
theorem c3817tr_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817tr.values = true := by
  decide +kernel
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3817tl c3817tr (by decide +kernel) c3817tl_closed c3817tr_closed
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 16091903217
noncomputable def c3818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400df3c7ff13037f3100c7c31f3c0030f0c3f30ffc00f1
noncomputable def c3818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcf333f38c3330fc30e03c83f2ff34ccdf334fcd00c8cce
noncomputable def c3818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3818tl c3818tr
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3818t⟩
theorem c3818tl_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tl.values = true := by
  decide +kernel
theorem c3818tr_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tr.values = true := by
  decide +kernel
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3818tl c3818tr (by decide +kernel) c3818tl_closed c3818tr_closed
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 15775103217
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c3400d3fc7ff130340f133c7c3100c0031fcc7cf1
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33f0c0cc3f3cfccce0f380f2f337fcd0fc8fce
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 16415103217
noncomputable def c3820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0dffc43f13fc400d33c7f3103c403100c00f0f0c7cf1
noncomputable def c3820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cfc33330fcf3f0f383f2333bfcdfc37ccd03c8fce
noncomputable def c3820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3820tl c3820tr
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820tl_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820tl.values = true := by
  decide +kernel
theorem c3820tr_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820tr.values = true := by
  decide +kernel
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3820tl c3820tr (by decide +kernel) c3820tl_closed c3820tr_closed
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 15467903217
noncomputable def c3821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0df0cbcf10034c0df0c40f100c303000c4cf1
noncomputable def c3821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffffef00cc3ff3f83fe0fcbc3e33f8ffe
noncomputable def c3821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3821tl c3821tr
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3821t⟩
theorem c3821tl_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tl.values = true := by
  decide +kernel
theorem c3821tr_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tr.values = true := by
  decide +kernel
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3821tl c3821tr (by decide +kernel) c3821tl_closed c3821tr_closed
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 16107903217
noncomputable def c3822tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b18b1d00018c58a04000239628101da000103573ae9fa7d80000000060173a80001805cea01e9f600000003281
noncomputable def c3822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfae6fd3f557eb98003d55fae63d3f554ff5807ab4d01fe3d5b0b407fbf56c2d000e00238d4ff5e9fab4d
noncomputable def c3822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166109) c3822tll c3822tlr
noncomputable def c3822trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ff6c61718003e311fb6000e8e47ed800062c538201da0472364003ead8c7d00000194e0800072c5382
noncomputable def c3822trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfae6fd5ab8feb98000aa3fae63d5ab8c003e3166973fd7ab62788ff580089f2000e000da5c003a396697
noncomputable def c3822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34226685382) c3822trl c3822trr
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31905122521) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x8e69fa00f56c6356c23967eac3d5b18b3f4f1e9e00200018000), (unpackWindows 5 3 5 0xfffae67fac0038000), c3822t⟩
theorem c3822tll_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822tll.values = true := by
  decide +kernel
theorem c3822tlr_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822tlr.values = true := by
  decide +kernel
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166109) c3822tll c3822tlr (by decide +kernel) c3822tll_closed c3822tlr_closed
theorem c3822trl_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822trl.values = true := by
  decide +kernel
theorem c3822trr_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822trr.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34226685382) c3822trl c3822trr (by decide +kernel) c3822trl_closed c3822trr_closed
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 2) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31905122521) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 15423103217
noncomputable def c3823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c340f1f3c7c3100c0031fcc7ff1
noncomputable def c3823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fcf3f33fc3f233fbfcdf334fcd03c8ffe
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3823t⟩
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tl.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tr.values = true := by
  decide +kernel
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 15365511277
noncomputable def c3824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33fc3f20038c0e03c4cf100c30300333c0d
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  decide +kernel
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 15365511337
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce33fc3f2f037f0d30380cc03c433000c3030ccc0cf1
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 15365511437
noncomputable def c3826tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f030f3c3c03c30f000c3030f0c03f0
noncomputable def c3826tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13ff3ffcf3f03fccff00f1
noncomputable def c3826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3826tll c3826tlr
noncomputable def c3826trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3f23fcbff2f337fcdffc7c0d33343f2
noncomputable def c3826trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffffce33ffcff0f3b3cecc38f0efc38fce
noncomputable def c3826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3826trl c3826trr
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3826t⟩
theorem c3826tll_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tll.values = true := by
  decide +kernel
theorem c3826tlr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tlr.values = true := by
  decide +kernel
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3826tll c3826tlr (by decide +kernel) c3826tll_closed c3826tlr_closed
theorem c3826trl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826trl.values = true := by
  decide +kernel
theorem c3826trr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826trr.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3826trl c3826trr (by decide +kernel) c3826trl_closed c3826trr_closed
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 15365511477
noncomputable def c3827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f230383ce03c4cf100c303003f3c0d
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  decide +kernel
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 15365511537
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc03c4cf10fc33f000c3030c3c00fc
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3c383ce33fc3f2f037ccdff34c0e
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 16072711217
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf230c8ccdf337c32c0340f1c3c703100c3c30f0c7c0d
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33333bccef0fc30e3c38c0e3fcbff2f03bf0e
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 15435911217
noncomputable def c3830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cb0320fc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300f0ce0f3bc0e0038c0e033b3ce
noncomputable def c3830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3830tl c3830tr
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3830t⟩
theorem c3830tl_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tl.values = true := by
  decide +kernel
theorem c3830tr_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tr.values = true := by
  decide +kernel
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3830tl c3830tr (by decide +kernel) c3830tl_closed c3830tr_closed
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 16075911217
noncomputable def c3831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c8032c0cb0f233370f1f037c3100c3c3003c7ccd
noncomputable def c3831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ccccef338c3f3c3830ecc38c0effcb00ef03bf0e
noncomputable def c3831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3831tl c3831tr
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3831t⟩
theorem c3831tl_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tl.values = true := by
  decide +kernel
theorem c3831tr_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tr.values = true := by
  decide +kernel
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3831tl c3831tr (by decide +kernel) c3831tl_closed c3831tr_closed
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 15439111217
noncomputable def c3832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0effc8c0ec00c3f2cfcb0f100c00f1f034ff2
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3832t⟩
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  decide +kernel
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 15381511237
noncomputable def c3833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c0e03c40300033c0d
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  decide +kernel
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 15381511257
noncomputable def c3834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc0e03c83f2333bc3103c430c00c000c00c7c0d
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  decide +kernel
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 15381511337
noncomputable def c3835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c0e03c40300033c0d
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3835t⟩
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  decide +kernel
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 15381511357
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc340f1f3c7ff100c7c3100c000c0c33f31
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fcf3f3038f0eff340f20fc8cce
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 15381511457
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cfffc343f23038f3103c403c00c033030c7c0d
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 15381511537
noncomputable def c3838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff303bfcd0fc8f0efc343f1f03403c00c00f003c7ccd
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3838t⟩
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  decide +kernel
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 15381511557
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c0e03c403000f3c0d
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 15381511577
noncomputable def c3840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0df0c7f3100c003c0cf00f1
noncomputable def c3840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3c38cce03c83f23038fce
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tl.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tr.values = true := by
  decide +kernel
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 15448711217
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3400df034ff133c7cf1ffc7f31f0c4331c3c0030c0c3330cfc00f1
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcf033f38c0330fccce3038f0e03cbccdff340320fc83ce
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 16088711217
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333430dfc3400df3c7ff1f037f3100c7c31f3c0030f0c3f30ffc00f1
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcf333f38c3330fcf0e303830e03c8fcdff340320fc8cce
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 16091911217
noncomputable def c3843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f37c0dfc34ccdf3c3ff000c3c30fcc00f1
noncomputable def c3843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc333ccccff303830e00c83f20038f0e
noncomputable def c3843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3843tl c3843tr
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843tl_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tl.values = true := by
  decide +kernel
theorem c3843tr_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tr.values = true := by
  decide +kernel
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3843tl c3843tr (by decide +kernel) c3843tl_closed c3843tr_closed
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 15775111217
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30380ce0c0fc0dfc34f3100c0c3103c43f2
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 16415111217
noncomputable def c3845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0fc7c0dfc34f3100c00f030c40f1
noncomputable def c3845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc03f33fc0ce0fc8c0e3c38333
noncomputable def c3845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3845tl c3845tr
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845tl_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845tl.values = true := by
  decide +kernel
theorem c3845tr_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845tr.values = true := by
  decide +kernel
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3845tl c3845tr (by decide +kernel) c3845tl_closed c3845tr_closed
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 15845511217
noncomputable def c3846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0c3400df037f0dffc3cf03fc3f3000c3c3033c00f1
noncomputable def c3846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330cc033c0cfc30cf83f230f80323f37fcd0cc8f3e
noncomputable def c3846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3846tl c3846tr
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846tl_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tl.values = true := by
  decide +kernel
theorem c3846tr_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tr.values = true := by
  decide +kernel
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3846tl c3846tr (by decide +kernel) c3846tl_closed c3846tr_closed
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 15909511217
noncomputable def c3847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c3847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccc33f0ccff30f833eff343320fc8f3e
noncomputable def c3847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3847tl c3847tr
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847tl_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847tl.values = true := by
  decide +kernel
theorem c3847tr_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847tr.values = true := by
  decide +kernel
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3847tl c3847tr (by decide +kernel) c3847tl_closed c3847tr_closed
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 16165511217
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff30f833eff343320fc8f3e
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 16293511217
noncomputable def c3849tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c3849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37f0cd00f3433cdfc03430cdfffc000f13c034f0cd
noncomputable def c3849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3849tll c3849tlr
noncomputable def c3849trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8303e3c0f8033efff340f3203f343fcd3ff3403f2
noncomputable def c3849trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0c3fcf0ff3cffc33f303cf83f3e3fcf83ff3
noncomputable def c3849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c3849trl c3849trr
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3849t⟩
theorem c3849tll_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849tll.values = true := by
  decide +kernel
theorem c3849tlr_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849tlr.values = true := by
  decide +kernel
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3849tll c3849tlr (by decide +kernel) c3849tll_closed c3849tlr_closed
theorem c3849trl_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849trl.values = true := by
  decide +kernel
theorem c3849trr_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849trr.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c3849trl c3849trr (by decide +kernel) c3849trl_closed c3849trr_closed
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 2) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 16485511217
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff30f833eff343320fc8f3e
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 16613511217
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffccf33fcccff30f833eff343320fc8f3e
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 15467911217
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc0df0c8cf100c303003c7cf1
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 16107911217
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf203c7c0d00c3c30f0c4ccd
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3f3cfbf3e30fbc3e0cf8cfe
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 15471111217
noncomputable def c3854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff3ffbc3e0ffbffe0fcbcf1f0340f100c303033c4c3e
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3854t⟩
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  decide +kernel
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 15413511237
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f230f80f100c000c0333c0d
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 15413511277
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3e33fcc3e0fc803e0cfbccdf037f0d03c403003c00cc0fc7fcd
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 15413511297
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc34cf10fc4ff130c4f3100c03f003300f1
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc03f0cfccff3cf80feff343f230f83fe
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 15413511337
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfffc343f230f80f100c03300333c0d
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 15413511357
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc340f1f3c7ff1f0c433100c00cc0f33f31
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30fcf3f30f8f3eff340f20fc8cfe
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 15413511437
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4c3c3cf00fc03c3cf000c3c30fcc3ff0
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e0cf8f3e3f37fcdfc34ccdf3343f2
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 15413511457
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df0340f100c00f003f03f1
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3e33fc03ef337fcd0fc8c3e
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 15413511477
noncomputable def c3862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f3c0d
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3862t⟩
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  decide +kernel
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 15413511497
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3f230f8cfef0c40f100c00fc0ff3c0d
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 15413511537
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fbfcd0fc8f3efc343f1f0340fc00c03f003c7ccd
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 15413511557
noncomputable def c3865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3eff343f23cfbc0dfc340f100c00fc0fc7ccd
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3865t⟩
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  decide +kernel
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 15413511577
noncomputable def c3866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f3c0d
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3866t⟩
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  decide +kernel
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 15807111217
noncomputable def c3867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc3e0fc803e030fc0d3c340f100c03303037f0d
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  decide +kernel
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 16447111217
noncomputable def c3868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf034f0dfc343f100c03f003c4c0d
noncomputable def c3868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcf3e0fc803e30f80f3
noncomputable def c3868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3868tl c3868tr
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3868t⟩
theorem c3868tl_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tl.values = true := by
  decide +kernel
theorem c3868tr_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tr.values = true := by
  decide +kernel
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3868tl c3868tr (by decide +kernel) c3868tl_closed c3868tr_closed
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 15365519257
noncomputable def c3869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c7c0d03cbc3100c300c00c40f1
noncomputable def c3869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcccecfc8ff2ffcbcce
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3869t⟩
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tl.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tr.values = true := by
  decide +kernel
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 15435919217
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc800ecfc80320fc8ff2f3c70f133c7c3100c303003c7c0d
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3fff38c03f0fc3cecf38cce033b0cef338fce
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 16075919217
noncomputable def c3871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf034cf1f3c40f100c3c30f0c70f1
noncomputable def c3871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bff2003b3f2f3340320fc8ff2
noncomputable def c3871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3871tll c3871tlr
noncomputable def c3871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33ff33ff0fc33f3cfcc333f3bfce0f3b0ce333bccecf38c3f
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3871t⟩
theorem c3871tll_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tll.values = true := by
  decide +kernel
theorem c3871tlr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tlr.values = true := by
  decide +kernel
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3871tll c3871tlr (by decide +kernel) c3871tll_closed c3871tlr_closed
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  decide +kernel
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 15381519237
noncomputable def c3872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc430c00c00f00fc3c31
noncomputable def c3872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcccef337fcd0fc8fce
noncomputable def c3872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3872tl c3872tr
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3872t⟩
theorem c3872tl_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tl.values = true := by
  decide +kernel
theorem c3872tr_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tr.values = true := by
  decide +kernel
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3872tl c3872tr (by decide +kernel) c3872tl_closed c3872tr_closed
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 15381519257
noncomputable def c3873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cce30fc0f100c030cf0c7c0d
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3873t⟩
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  decide +kernel
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 15381519277
noncomputable def c3874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f23338c3f03c7c0d00c030cf0c40f2
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3874t⟩
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  decide +kernel
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 15381519337
noncomputable def c3875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fff0d0fc8ccefcc40f100c030cf0c7c0d
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3875t⟩
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  decide +kernel
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 15381519357
noncomputable def c3876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0df0c7f3100c030c00c40f1
noncomputable def c3876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccceff340f20fc8fce
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3876t⟩
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tl.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tr.values = true := by
  decide +kernel
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 15381519457
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f034cf1f3c4ff1f0c7f3100c03300cf00f1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33383cef337fcd0fc8fce
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 15381519477
noncomputable def c3878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3f333bcf20fcbccef037c3103c4f3c00c033cfcf0cf2
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3878t⟩
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  decide +kernel
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 15381519537
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f3100c00f00cf00f1
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcccef337fcd0fc8fce
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 15381519557
noncomputable def c3880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fff0d0fc8ccefcc40f100c033cf0c7c0d
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3880t⟩
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  decide +kernel
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 15381519577
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f3100c033cf0c40f1
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccceff340f20fc8fce
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 15768719217
noncomputable def c3882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff0fc8cce000fc0d0c37f3100c3c3103c7f0d
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3882t⟩
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  decide +kernel
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 16408719217
noncomputable def c3883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc343f1ffc7c0dfcc40f100c00f0f0c7cf1
noncomputable def c3883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3338fcef337fcd0fc8033
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3883t⟩
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tl.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tr.values = true := by
  decide +kernel
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 15775119217
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df334ff1ffc7c0d03c4cf100c3c31fcc7cf1
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33f3cfccff3f383030fc8cce0f38c3f
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 16415119217
noncomputable def c3885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d0fc4ff1ffc40f133c7c3100c00f0fcc7cf1
noncomputable def c3885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f0f38fceff343f23338333
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3885t⟩
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tl.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885tr.values = true := by
  decide +kernel
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 15397519257
noncomputable def c3886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff3f83f233f8c3f33c80f1f03703100c3c0cf0c7cf2
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3886t⟩
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  decide +kernel
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 15397519337
noncomputable def c3887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33ffc0d0fc8cfef033c3100c000c30300f1
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3887t⟩
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  decide +kernel
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 15397519437
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd33c7cf1f037cfcf0c7c3c00c3c3033f00f1
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33ffc3f0cfcf3f3ffbffe33fbcfe0ff8c3f
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 15397519537
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30fcf3fff343f2ffc7c0df334cfe
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 15467919217
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c7c0df0c80f100c3030f0c4cf1
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff00cc3ff0fcffe33fbcfe0ffbffe
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 16107919217
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc3e3337ccdf0c8cf1f3c7c3100c3c3003c7c0d
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33ffc3f0cfcf3ffffbc33f3f83fe3ff8c3f
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 15413519237
noncomputable def c3892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33ffc0d0fc8cfe0f33c3100c000c03300f1
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3892t⟩
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  decide +kernel
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 15413519277
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3343f1ffc7c0df0c40f100c03f00f33cf1
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc3fe0fc80fe33f8ffe
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 15413519297
noncomputable def c3894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdffc43f13fc4c0d33c7c3103c43cc00c03f030c7cf1
noncomputable def c3894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc33f3cfccff00fc3fe3ff80feff343f233f8c3f
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3894t⟩
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tl.values = true := by
  decide +kernel
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tr.values = true := by
  decide +kernel
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 15413519337
noncomputable def c3895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc7c3100c03300f33f31
noncomputable def c3895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccfef337fcd0fc8ffe
noncomputable def c3895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3895tl c3895tr
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895tl_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tl.values = true := by
  decide +kernel
theorem c3895tr_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895tr.values = true := by
  decide +kernel
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3895tl c3895tr (by decide +kernel) c3895tl_closed c3895tr_closed
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 15413519357
noncomputable def c3896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0d0cc7f3100c03ccf0c40f1
noncomputable def c3896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccfeff340f20fc8ffe
noncomputable def c3896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3896tl c3896tr
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896tl_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tl.values = true := by
  decide +kernel
theorem c3896tr_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tr.values = true := by
  decide +kernel
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3896tl c3896tr (by decide +kernel) c3896tl_closed c3896tr_closed
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 15413519437
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc4cf1f0c40f1f3c4ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffff3f33fc33f30ffc3f3cfcffef3f83fe0fc8ccdf337fcd33fbffe
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 15413519457
noncomputable def c3898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd0fc4ff1ffc40f133c43fc00c03f0f0c7cf1
noncomputable def c3898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3f0cfcf3f33f83fe3f37fcd0fc8ffe
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tl.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tr.values = true := by
  decide +kernel
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 15413519477
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfe30fc0f100c03fcf0c7c0d
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 15413519497
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8cfe30fc0f100c03fcf0c7c0d
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 15413519537
noncomputable def c3901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7c3100c03f00ff00f1
noncomputable def c3901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffeff343f233f8c3f
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tl.values = true := by
  decide +kernel
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tr.values = true := by
  decide +kernel
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 15413519557
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0343f1ffc40f100c03fcf0c7cf1
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffeff343f233f8c3f
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 15413519577
noncomputable def c3903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcffe0fc8cfe30ffccdffc7c0d03c40300ff3c31f3c7fcd
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  decide +kernel
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 15800719217
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdffc7c0dfc340f100c3c31fcc7cf1
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcffeff343f233f8303
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 16440719217
noncomputable def c3905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f100c00f0f0c7cf1
noncomputable def c3905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33f8ffe0f37fcd0fc8333
noncomputable def c3905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3905tl c3905tr
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905tl_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tl.values = true := by
  decide +kernel
theorem c3905tr_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tr.values = true := by
  decide +kernel
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3905tl c3905tr (by decide +kernel) c3905tl_closed c3905tr_closed
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 15807119217
noncomputable def c3906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337c0d3fc7ff1fc340f133c7c3100c0330fcc7cf1
noncomputable def c3906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fcffe0f0ccfeff343f20ff8c3f
noncomputable def c3906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3906tl c3906tr
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906tl_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tl.values = true := by
  decide +kernel
theorem c3906tr_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906tr.values = true := by
  decide +kernel
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3906tl c3906tr (by decide +kernel) c3906tl_closed c3906tr_closed
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 16447119217
noncomputable def c3907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3fc7ff1f034cf1f3c7c3100c03f003c43f1
noncomputable def c3907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0cfcf3f33fcffe0fcccfeff343f20ff8c3f
noncomputable def c3907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3907tl c3907tr
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907tl_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tl.values = true := by
  decide +kernel
theorem c3907tr_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907tr.values = true := by
  decide +kernel
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3907tl c3907tr (by decide +kernel) c3907tl_closed c3907tr_closed
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 15423135237
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd3c0f7f03d3c3c400f1f03c7f0f13c333c00cfc033c030000c30030fc0c3f0cc
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffc3fff3fe0c3fc0fff0cff8f3f2fcfcbf3fd0cff4f3fd00fc8f3fe
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 2) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 2) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 2) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 15423135257
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f703100c3c30f033c31
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffcfef3c83f233fbc3f
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 15554335277
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fcff20fcb3f2ffcbcfdf0f4cfd03c4030f0c3c0cc3c7032
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 15618335277
noncomputable def c3911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40f100c3c30f0330f1
noncomputable def c3911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc003cfc8ff2ffcb003
noncomputable def c3911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3911tl c3911tr
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3911t⟩
theorem c3911tl_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tl.values = true := by
  decide +kernel
theorem c3911tr_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tr.values = true := by
  decide +kernel
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3911tl c3911tr (by decide +kernel) c3911tl_closed c3911tr_closed
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 15746335277
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f700c00c3c300033c0c
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffc8c0333ff3f200cb0320fc8ff2
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 15810335277
noncomputable def c3913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f70f100f703d3033c0c00c0c30f0c00f1
noncomputable def c3913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffff2300ccff0fcb3f233f7cfdc0c8ff2
noncomputable def c3913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3913tl c3913tr
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3913t⟩
theorem c3913tl_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tl.values = true := by
  decide +kernel
theorem c3913tr_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tr.values = true := by
  decide +kernel
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3913tl c3913tr (by decide +kernel) c3913tl_closed c3913tr_closed
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 16066335277
noncomputable def c3914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffcbcfdf0f4cfd03c4030f0c3c0cc3c7032
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3914t⟩
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  decide +kernel
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 16194335277
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40f100c3c30f0330f1
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffff20fcb3f23fc8c33
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 16258335277
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0330f1
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffff20fcb3f23fc8c33
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 16450335277
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7c0c00c3c3030300f1
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffc8c3333ff3f2f3f70320fc8ff2
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 16578335277
noncomputable def c3918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40f100c3c30f0330f1
noncomputable def c3918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffff20fcb3f23fc8c33
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3918t⟩
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tl.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tr.values = true := by
  decide +kernel
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 15426335297
noncomputable def c3919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc00ccff3fc83f2cfcbff233f70f1f0f7c0c00c3c3003c7cfd
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3919t⟩
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  decide +kernel
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 15554335297
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4cfdf3f40f100c3c30f0330f1
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333ffff20fcb3f23fcb003
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 15618335297
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff00333ffff2cfc8ff2000fcfdf0f4cfd03c4030f0c3c0cc3c43f2
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 15746335297
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300333ffcfd03f4cfd0fcbc0c03c7c3000c0c303033c3d
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 16066335297
noncomputable def c3923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1f0f4c0c00c0c30f0c3c0c
noncomputable def c3923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcb03333ff3f233f7cfd0fc8ff2
noncomputable def c3923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3923tl c3923tr
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3923t⟩
theorem c3923tl_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tl.values = true := by
  decide +kernel
theorem c3923tr_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tr.values = true := by
  decide +kernel
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3923tl c3923tr (by decide +kernel) c3923tl_closed c3923tr_closed
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 16194335297
noncomputable def c3924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0f4cfdf3f40f100c3c30f0330f1
noncomputable def c3924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffff20fcb3f23fcb033
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3924t⟩
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  decide +kernel
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 16258335297
noncomputable def c3925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0330f1
noncomputable def c3925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff033cfc8ff2ffc8c33
noncomputable def c3925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3925tl c3925tr
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3925t⟩
theorem c3925tl_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tl.values = true := by
  decide +kernel
theorem c3925tr_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tr.values = true := by
  decide +kernel
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3925tl c3925tr (by decide +kernel) c3925tl_closed c3925tr_closed
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 16578335297
noncomputable def c3926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cccfff3f7c3d33f7c0c00c3c3003c43f2
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3926t⟩
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  decide +kernel
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 15362335337
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f233ffc3d33f7cfd3033c0c00c3c3000300f1
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 15362335357
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccfdf3f43f203c4c3d00c3c30f033c3d
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 15381535377
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0c3fcf0fd00fc8000efc03000f1000c3f0300c030f03d
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 2) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 15413535377
noncomputable def c3930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10f333fccc0c333fc0cfcc33f0ccff3c3f0f0033c3fc30000c3f030fccc3f00c
noncomputable def c3930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff0c3fc3cff00cf8f03e3f0f8f33e00fc8fcfd3cff4f33d3c0f4fc3d3c3f40ff2
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3930t⟩
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tl.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930tr.values = true := by
  decide +kernel
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 2) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 15423135377
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f83f230f80ff33f4c3df0f7c0c00c3c3003c7cfd
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 15381535397
noncomputable def c3932tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33fff0fc030330cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c3932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10fcc400f1fc3c7f031ff333f3ccfff303331
noncomputable def c3932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3932tll c3932tlr
noncomputable def c3932trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23c3f4f3fd3fff4f33dfcfc7fff13c0f4ff3d
noncomputable def c3932trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3ccfcff3f0c3fcf03f03338f3ce3ff380c3f
noncomputable def c3932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c3932trl c3932trr
noncomputable def c3932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c3932tl c3932tr
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3932t⟩
theorem c3932tll_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932tll.values = true := by
  decide +kernel
theorem c3932tlr_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932tlr.values = true := by
  decide +kernel
theorem c3932tl_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3932tll c3932tlr (by decide +kernel) c3932tll_closed c3932tlr_closed
theorem c3932trl_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932trl.values = true := by
  decide +kernel
theorem c3932trr_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932trr.values = true := by
  decide +kernel
theorem c3932tr_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c3932trl c3932trr (by decide +kernel) c3932trl_closed c3932trr_closed
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 2) c3932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c3932tl c3932tr (by decide +kernel) c3932tl_closed c3932tr_closed
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 15413535397
noncomputable def c3933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3033ccfcf33f00c000c3f03003fc3f0cc
noncomputable def c3933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc40ff10ffc433f1fc0c400f1fc3c7f3f1
noncomputable def c3933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c3933tll c3933tlr
noncomputable def c3933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc30ff0cffc0f3f3c0fcf33f3fcfc0ffe3c3f8f3fe00fc8f0fd3cff4fffd03fc8fffe
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3933t⟩
theorem c3933tll_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tll.values = true := by
  decide +kernel
theorem c3933tlr_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tlr.values = true := by
  decide +kernel
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c3933tll c3933tlr (by decide +kernel) c3933tll_closed c3933tlr_closed
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tr.values = true := by
  decide +kernel
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 15423135397
noncomputable def c3934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c30f0300f1
noncomputable def c3934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfe30fccff
noncomputable def c3934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3934tl c3934tr
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3934t⟩
theorem c3934tl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tl.values = true := by
  decide +kernel
theorem c3934tr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tr.values = true := by
  decide +kernel
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3934tl c3934tr (by decide +kernel) c3934tl_closed c3934tr_closed
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 15362335437
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f7cfd0fc80f100c3c30f0f3c3d
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 15423135457
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83f233f8cff33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 15554335477
noncomputable def c3937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40f100c3c30f0f30f1
noncomputable def c3937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffff20fcb3f23fc8c03
noncomputable def c3937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3937tl c3937tr
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3937t⟩
theorem c3937tl_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tl.values = true := by
  decide +kernel
theorem c3937tr_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937tr.values = true := by
  decide +kernel
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3937tl c3937tr (by decide +kernel) c3937tl_closed c3937tr_closed
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 15618335477
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f40f100c3c30f0f30f1
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003cfc8ff2ffcb003
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 15746335477
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff3f7c320fc80f1f0f4c3c00c3c30f0f0cfd
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 15810335477
noncomputable def c3940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccfff3f7c320fc8c3df0f7c3c00c3c3003c4cfd
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3940t⟩
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  decide +kernel
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 16066335477
noncomputable def c3941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3941t⟩
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  decide +kernel
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 16194335477
noncomputable def c3942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3942t⟩
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  decide +kernel
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 16258335477
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 16450335477
noncomputable def c3944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3944t⟩
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  decide +kernel
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 16578335477
noncomputable def c3945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c83f2f0cfc3d33f7c3c00c3c3003c7cfd
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3945t⟩
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  decide +kernel
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 15554335497
noncomputable def c3946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0f30f1
noncomputable def c3946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffff20fcb3f23fc8c03
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3946t⟩
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tl.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tr.values = true := by
  decide +kernel
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 15618335497
noncomputable def c3947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0f30f1
noncomputable def c3947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003cfc8ff2ffcb003
noncomputable def c3947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3947tl c3947tr
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3947t⟩
theorem c3947tl_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tl.values = true := by
  decide +kernel
theorem c3947tr_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tr.values = true := by
  decide +kernel
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3947tl c3947tr (by decide +kernel) c3947tl_closed c3947tr_closed
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 15746335497
noncomputable def c3948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fccfdf3f43f2f0f00f100c3c3030f3c3d
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3948t⟩
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  decide +kernel
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 15810335497
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fccfdf3f43f203c4c3d00c3c30f0f3c3d
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 16066335497
noncomputable def c3950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfd0fcbc3303c7c3d00c3c30f0f0cfd
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3950t⟩
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  decide +kernel
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 16194335497
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 16258335497
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfd0fcbc3303c7c3d00c3c30f0f0cfd
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 16450335497
noncomputable def c3953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfd0fcbc3303c7c3d00c3c30f0f0cfd
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3953t⟩
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  decide +kernel
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 16578335497
noncomputable def c3954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfd0fcbc3303c7c3d00c3c30f0f0cfd
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3954t⟩
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  decide +kernel
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 15362335537
noncomputable def c3955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c3955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f233ffcfd0fc7c3d33f7ffd
noncomputable def c3955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3955tl c3955tr
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3955t⟩
theorem c3955tl_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tl.values = true := by
  decide +kernel
theorem c3955tr_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tr.values = true := by
  decide +kernel
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3955tl c3955tr (by decide +kernel) c3955tl_closed c3955tr_closed
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 15362335557
noncomputable def c3956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f7cfd0fc80f100c3c30f0f3c3d
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3956t⟩
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  decide +kernel
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 15423135577
noncomputable def c3957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fccfef3f83fff3f7c3d33f7c3c00c3c3003c43f2
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3957t⟩
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  decide +kernel
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 15362335597
noncomputable def c3958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfd0fc8cff03c7c3d00c3c30f0f0cfd
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  decide +kernel
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 15435943217
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2f0f4032cfcb0f133c7c3100c303003c7cf1
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300fcce0f3b0cec0380ce333b3ce
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 16075943217
noncomputable def c3960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4cfdf3f40f100c3c30f0c70f1
noncomputable def c3960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333ff00ecfc8ff2ffc8cce
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3960t⟩
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  decide +kernel
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 15381543277
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f1c3c7c3d3c33f0c00c030ccc33c31
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3f33ffff20fcb3f23fc8cce
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 15381543377
noncomputable def c3962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1003c7f0f1ff3c7fc31fccc43f0c000c0330cfc0c7ff31
noncomputable def c3962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fcfcce3cf38ffce00fc80c0e3f0f4f33d3fcf4f0ce
noncomputable def c3962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3962tl c3962tr
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3962t⟩
theorem c3962tl_closed : every (GhostNGram.checkLocal c3962M c3962S 2) c3962tl.values = true := by
  decide +kernel
theorem c3962tr_closed : every (GhostNGram.checkLocal c3962M c3962S 2) c3962tr.values = true := by
  decide +kernel
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 2) c3962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3962tl c3962tr (by decide +kernel) c3962tl_closed c3962tr_closed
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 15381543397
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1003c7f0f1033c7f0310ccc4330c000c003300fc303f31
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fcf3ce3ff380c3f00fc8f0ce3c0f4f33d3fcf40cce
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 2) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 2) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 2) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 15381543477
noncomputable def c3964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff333bcf20fcbccef0f7c3103c4f3c00c033cfcf0cf2
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3964t⟩
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  decide +kernel
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 16091943217
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3dffc7c3d33f40f1f0c7f31f3c0030f0c3f30ffc3cf1
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3ccccffff3bcce3f38c33fc3830e3c38c0e0fc800ef038cce
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 15775143217
noncomputable def c3966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7ffdffc7c3dfcf4cf1f3c7f3100c3c3103c4ff1
noncomputable def c3966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33f3cfff3f3f3bfce333bcce0f38303
noncomputable def c3966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3966tl c3966tr
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3966t⟩
theorem c3966tl_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tl.values = true := by
  decide +kernel
theorem c3966tr_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tr.values = true := by
  decide +kernel
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3966tl c3966tr (by decide +kernel) c3966tl_closed c3966tr_closed
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 16415143217
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3df3f7ff10fc4ff1f0f40f133c7c3100c00f0fcc7cf1
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cfcf3ffcfcfceff3bcce0fc8cce0f38333
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 15467943217
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcf1f0f40f100c3030f0c4cf1
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 16107943217
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
