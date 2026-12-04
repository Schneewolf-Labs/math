import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3807M : Machine 4 := unpackMachine4 22629499217
noncomputable def c3807tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1db695a4f5af8ae5693d8be2b95a4f62f8800b93d000e01d2cd5af8800b93d01dab95a4f40768003a250001695a4740000e9691d00012b4880400000001803b520000600000000320100014b48804003cad2b35
noncomputable def c3807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6be2002df280005a4438201da0001239f178332b457c5f2b4ad14ed78332b4500000190e09f178172b458be200664f4ed78172b458be3995a4f62f8da5693d01db995a4f5af8e65693d6be200664f4ed7cad2b45
noncomputable def c3807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853507332413) c3807tll c3807tlr
noncomputable def c3807trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8be2000df4a2f880197ca6be2000df4a2f88e967ca01da3a59f29af88e967ca6be20065f29af8e6567ca8be36959f28076e6567ca01db6959f28076ae567ca6be2b959f2a2f8ae567ca6be36959f2a2f8e6567ca
noncomputable def c3807trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f178000ce73b5e01d236df1780748db3b5e0cca36ced7d2d28db7c5f4b4a36df1783328db3b5f2b4a36ced781728db7c5e05ca36c003d2d2693000e000da4c003cad26937c5e00032bdf17cad28db
noncomputable def c3807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136612013455) c3807trl c3807trr
noncomputable def c3807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403168466890) c3807tl c3807tr
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x191d2d995ad2b2e5600e80cca9694ad202e4002c0018000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c3807t⟩
theorem c3807tll_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807tll.values = true := by
  decide +kernel
theorem c3807tlr_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807tlr.values = true := by
  decide +kernel
theorem c3807tl_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853507332413) c3807tll c3807tlr (by decide +kernel) c3807tll_closed c3807tlr_closed
theorem c3807trl_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807trl.values = true := by
  decide +kernel
theorem c3807trr_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807trr.values = true := by
  decide +kernel
theorem c3807tr_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136612013455) c3807trl c3807trr (by decide +kernel) c3807trl_closed c3807trr_closed
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 2) c3807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403168466890) c3807tl c3807tr (by decide +kernel) c3807tl_closed c3807tr_closed
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 869507237
noncomputable def c3808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c3808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c133073ccc333ccc0f33fcc
noncomputable def c3808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3808tll c3808tlr
noncomputable def c3808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fb3323ccbf323f37fcdf3343cdcf34332
noncomputable def c3808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfcfeccf8f3efcfbffe
noncomputable def c3808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3808trl c3808trr
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3808t⟩
theorem c3808tll_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tll.values = true := by
  decide +kernel
theorem c3808tlr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tlr.values = true := by
  decide +kernel
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3808tll c3808tlr (by decide +kernel) c3808tll_closed c3808tlr_closed
theorem c3808trl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trl.values = true := by
  decide +kernel
theorem c3808trr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trr.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3808trl c3808trr (by decide +kernel) c3808trl_closed c3808trr_closed
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 869507257
noncomputable def c3809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff0f033cf000c3c3033c0ff0
noncomputable def c3809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc0040c1c034ccd
noncomputable def c3809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3809tll c3809tlr
noncomputable def c3809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbf32f0f8332ff34c32f0c8f32
noncomputable def c3809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33fcfbcfefff8cf3
noncomputable def c3809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3809trl c3809trr
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3809t⟩
theorem c3809tll_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tll.values = true := by
  decide +kernel
theorem c3809tlr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tlr.values = true := by
  decide +kernel
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3809tll c3809tlr (by decide +kernel) c3809tll_closed c3809tlr_closed
theorem c3809trl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809trl.values = true := by
  decide +kernel
theorem c3809trr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809trr.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3809trl c3809trr (by decide +kernel) c3809trl_closed c3809trr_closed
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 869507277
noncomputable def c3810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c3810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdff300c1c304ccd
noncomputable def c3810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3810tll c3810tlr
noncomputable def c3810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03ef0f833eccc8f32c0cbc320ccbf32
noncomputable def c3810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fff8c33c3fbcfecffbc33
noncomputable def c3810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3810trl c3810trr
noncomputable def c3810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3810tl c3810tr
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3810t⟩
theorem c3810tll_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tll.values = true := by
  decide +kernel
theorem c3810tlr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tlr.values = true := by
  decide +kernel
theorem c3810tl_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3810tll c3810tlr (by decide +kernel) c3810tll_closed c3810tlr_closed
theorem c3810trl_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810trl.values = true := by
  decide +kernel
theorem c3810trr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810trr.values = true := by
  decide +kernel
theorem c3810tr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3810trl c3810trr (by decide +kernel) c3810trl_closed c3810trr_closed
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3810tl c3810tr (by decide +kernel) c3810tl_closed c3810tr_closed
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 869507337
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fcc3c30c0cf033f0cffc3cf03fc3f3000c3c3033c000c
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0fbfcd0cc83cd3337ccd3f3433e
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 869507357
noncomputable def c3812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c3812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037fccf033f0cf3300c1
noncomputable def c3812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3812tll c3812tlr
noncomputable def c3812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbfcd0cc83cd0334ccdf334fcd
noncomputable def c3812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3ef0f833e3cfbcfe
noncomputable def c3812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3812trl c3812trr
noncomputable def c3812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3812tl c3812tr
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3812t⟩
theorem c3812tll_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tll.values = true := by
  decide +kernel
theorem c3812tlr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tlr.values = true := by
  decide +kernel
theorem c3812tl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3812tll c3812tlr (by decide +kernel) c3812tll_closed c3812tlr_closed
theorem c3812trl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812trl.values = true := by
  decide +kernel
theorem c3812trr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812trr.values = true := by
  decide +kernel
theorem c3812tr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3812trl c3812trr (by decide +kernel) c3812trl_closed c3812trr_closed
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3812tl c3812tr (by decide +kernel) c3812tl_closed c3812tr_closed
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 869507377
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf333fcc0304ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbc3e0cf83323f37fcd30f8f3e
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 869507437
noncomputable def c3814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc0304ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcff3ef3fbffef0f833e3f37fcd0cc8f3e
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3814t⟩
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  decide +kernel
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 869507457
noncomputable def c3815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337c01f3f3ffc0304ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8c3ef0fbfcd0f34fcd0cc833e
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3815t⟩
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tl.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815tr.values = true := by
  decide +kernel
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 869507477
noncomputable def c3816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f3fbffef0cc33e3cf8332ff37c32f0fbf3e
noncomputable def c3816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3816tl c3816tr
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3816t⟩
theorem c3816tl_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tl.values = true := by
  decide +kernel
theorem c3816tr_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tr.values = true := by
  decide +kernel
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3816tl c3816tr (by decide +kernel) c3816tl_closed c3816tr_closed
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 869507537
noncomputable def c3817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c3817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0fbfcd0cc83cd3337ccd3f3433e
noncomputable def c3817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3817tl c3817tr
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3817t⟩
theorem c3817tl_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817tl.values = true := by
  decide +kernel
theorem c3817tr_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817tr.values = true := by
  decide +kernel
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3817tl c3817tr (by decide +kernel) c3817tl_closed c3817tr_closed
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 869507557
noncomputable def c3818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc0304ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcff3ef3fbffef0f833e3f37fcd0cc8f3e
noncomputable def c3818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3818tl c3818tr
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3818t⟩
theorem c3818tl_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tl.values = true := by
  decide +kernel
theorem c3818tr_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818tr.values = true := by
  decide +kernel
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3818tl c3818tr (by decide +kernel) c3818tl_closed c3818tr_closed
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 869507577
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f3f8ffefff8f3efcfbc3eff343320cf8cfe
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 3429515217
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f33cff32f0fbcf30cc8ccdf3340c100c3c30c304f32
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 4709515217
noncomputable def c3821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8ccdf3340c100c3c30c307032
noncomputable def c3821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cccf3c3cbc3e30cfcf3
noncomputable def c3821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3821tl c3821tr
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3821t⟩
theorem c3821tl_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tl.values = true := by
  decide +kernel
theorem c3821tr_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821tr.values = true := by
  decide +kernel
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3821tl c3821tr (by decide +kernel) c3821tl_closed c3821tr_closed
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 5989515217
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3ccf3f0f80f3c3cfcf3
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 9829515217
noncomputable def c3823tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ed20000e0931e800ca450012ca62915274800038200018a608040000ed8a1d00000000600ef580001800000000c8040778003b2d
noncomputable def c3823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27b98194de24c7a000e3680778194de27ee6065378a7b98000db200014c10e08077800058e7ee600036c80048ed88d2
noncomputable def c3823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3823tll c3823tlr
noncomputable def c3823trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf8a61e4e3d8800060f000e000de4c003b298793da4e000120f73d80004837ee74c5378a7b9d314de23a4e000120c0005b14483
noncomputable def c3823trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x988194c773bf78a6274f73de2989d3026201dbb8cefdb2989d3000e01db0fcefd800c9d3dcf6003274f73db2989d3
noncomputable def c3823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87116839) c3823trl c3823trr
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32165154274) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xed8c530ca6003b5314032800300018000), (unpackWindows 14 3 5 0x131eee7b3bf73dcdfb9813101df3da52748009da4e749c0038000), c3823t⟩
theorem c3823tll_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823tll.values = true := by
  decide +kernel
theorem c3823tlr_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823tlr.values = true := by
  decide +kernel
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3823tll c3823tlr (by decide +kernel) c3823tll_closed c3823tlr_closed
theorem c3823trl_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823trl.values = true := by
  decide +kernel
theorem c3823trr_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823trr.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87116839) c3823trl c3823trr (by decide +kernel) c3823trl_closed c3823trr_closed
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 2) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32165154274) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 11109515217
noncomputable def c3824tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f0fffc3f0f03fcc3ff30ff3c0f330fccc3f030000c0f0300ccc03f30
noncomputable def c3824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf23f3c830f2030c803323c3c8fccd3cf340ccd0c334f0cd0f334ffcd
noncomputable def c3824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3824tll c3824tlr
noncomputable def c3824trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30f3cc33333fcf803330fccc3c3e3f0f8f03e3ffc8303e030f8f33e
noncomputable def c3824trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3fffcfffc3ff0cfff33ff30f0fc3c330ffc03c030f3cc3cff0f
noncomputable def c3824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c3824trl c3824trr
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3824t⟩
theorem c3824tll_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824tll.values = true := by
  decide +kernel
theorem c3824tlr_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824tlr.values = true := by
  decide +kernel
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3824tll c3824tlr (by decide +kernel) c3824tll_closed c3824tlr_closed
theorem c3824trl_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824trl.values = true := by
  decide +kernel
theorem c3824trr_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824trr.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c3824trl c3824trr (by decide +kernel) c3824trl_closed c3824trr_closed
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 2) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 12389515217
noncomputable def c3825tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x48e96cca4e76000e348000006438201de000163b79d8000cb201de000e8b5274800038200000000600ef580001800000000c8077948000382
noncomputable def c3825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcee2000183f3bc800048300014b4920c0005a56483de772b4b368e938000483de76064b368004cad2cda4e772b4b36b2938000483
noncomputable def c3825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347950292186) c3825tll c3825tlr
noncomputable def c3825trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef3695b72c09cb256dcbcef2c95b72c09cda56dcb4e76003251f79d800c94700003a5a47c0004ad2b27000e01d2cff3bc800cdcb
noncomputable def c3825trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef32b4adbc09c8192b6fcef2064adbc09ccad2b6f0013695a59d39dda569670012c95a59d39db256967de76c95a59f79dda56967
noncomputable def c3825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42010627547) c3825trl c3825trr
noncomputable def c3825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538323) c3825tl c3825tr
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe96b4acc95803a4ad2032400300018000), (unpackWindows 12 3 5 0xde769cef3bc813901dfbca52748009ca4e749c0038000), c3825t⟩
theorem c3825tll_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825tll.values = true := by
  decide +kernel
theorem c3825tlr_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825tlr.values = true := by
  decide +kernel
theorem c3825tl_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347950292186) c3825tll c3825tlr (by decide +kernel) c3825tll_closed c3825tlr_closed
theorem c3825trl_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825trl.values = true := by
  decide +kernel
theorem c3825trr_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825trr.values = true := by
  decide +kernel
theorem c3825tr_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42010627547) c3825trl c3825trr (by decide +kernel) c3825trl_closed c3825trr_closed
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 2) c3825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538323) c3825tl c3825tr (by decide +kernel) c3825tl_closed c3825tr_closed
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 16229515217
noncomputable def c3826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00400c10ffc0fff0fffc033f03cfc0f0f0000c3f030fc3c3f3f0
noncomputable def c3826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf34f3cdfc034f0cdfc3343fc13ff04f3c1fc30433c1fcf07ffc1
noncomputable def c3826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c3826tll c3826tlr
noncomputable def c3826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf83f3e3c0f8333e3ccf803320cfc8ffcd03f343fcdfff343ff2
noncomputable def c3826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3f3f3fcfcf0ff0ccfcf33f03ccc30f33c0fc0f3f
noncomputable def c3826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c3826trl c3826trr
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3826t⟩
theorem c3826tll_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826tll.values = true := by
  decide +kernel
theorem c3826tlr_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826tlr.values = true := by
  decide +kernel
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c3826tll c3826tlr (by decide +kernel) c3826tll_closed c3826tlr_closed
theorem c3826trl_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826trl.values = true := by
  decide +kernel
theorem c3826trr_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826trr.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c3826trl c3826trr (by decide +kernel) c3826trl_closed c3826trr_closed
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 2) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 17509515217
noncomputable def c3827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccf3f0fbc33f0fccf2f0c83323334030f0c00c1f337cf2
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3827t⟩
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  decide +kernel
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 18789515217
noncomputable def c3828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfcf30cffccd0cc80c100c3c303337c3e
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3828t⟩
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  decide +kernel
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 22629515217
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd0333430cd3c3343ccd00307f3f0fffc3f0f0000c3f030ff3c00cc1
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f00cfcf33f0c3ccff3e00cccf03e0c3c83cf23ccf83cf3
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 2) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 2) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 2) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 869531237
noncomputable def c3830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdf304cfdc307ccc0304cc1f033cf0c033c3000c303033c0ccc
noncomputable def c3830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cf833eccfbf3efccb3323ccbffdcff4ffd0ccbc3e
noncomputable def c3830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3830tl c3830tr
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3830t⟩
theorem c3830tl_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tl.values = true := by
  decide +kernel
theorem c3830tr_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tr.values = true := by
  decide +kernel
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3830tl c3830tr (by decide +kernel) c3830tl_closed c3830tr_closed
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 869531257
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0f80c133f7c0c00c3c30c007cfd
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 869531277
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c30f0330c1
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 869531297
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80c100c3c30f0330c1
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fccb033
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 869531337
noncomputable def c3834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cccfdf3f43323033c0c00c3c3000300c1
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3834t⟩
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  decide +kernel
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 869531357
noncomputable def c3835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cccfdf3f43320304c3d00c3c30f033c3d
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3835t⟩
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  decide +kernel
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 869531377
noncomputable def c3836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33230fbc3e0304cfd00c3c30f033cfd
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3836t⟩
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  decide +kernel
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 869531437
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f3f4332f0f80c100c3c30f0f0cfd
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 869531457
noncomputable def c3838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3ef0040c100c3c30f0f0cfd
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3838t⟩
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  decide +kernel
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 869531477
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 869531497
noncomputable def c3840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3840t⟩
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  decide +kernel
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 869531537
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc3320f04cfdf3f7c3e
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 869531557
noncomputable def c3842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f3f4332f0f80c100c3c30f0f0cfd
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3842t⟩
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  decide +kernel
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 869531577
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe33cc332f0f8cfe0304cfd00c3c30f0f3cfd
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 869539217
noncomputable def c3844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3e0307c3d00c3c30f004cfd
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3844t⟩
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  decide +kernel
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 869547217
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332f0f8cfd00c3c300307cfd
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 3429555217
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc3ef0c8332f0cccfdf3f700100c3c300304c32
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 4709555217
noncomputable def c3847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3f7032f0cb0c100c3c300304cfd
noncomputable def c3847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333ccbf32f0fbc33
noncomputable def c3847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3847tl c3847tr
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3847t⟩
theorem c3847tl_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847tl.values = true := by
  decide +kernel
theorem c3847tr_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847tr.values = true := by
  decide +kernel
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3847tl c3847tr (by decide +kernel) c3847tl_closed c3847tr_closed
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 5989555217
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3f4c32f0cb0c100c3c300304cfd
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3cf0333ccbf32f0fbc33
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 9829555217
noncomputable def c3849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc3ef0c8332f0cfc3d33f40c100c3c3030f7cfd
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  decide +kernel
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 11109555217
noncomputable def c3850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0f8cf333f7cfd00c3c300304332
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3850t⟩
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  decide +kernel
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 12389555217
noncomputable def c3851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cfc3e00cccf3f0cbcfd30c80c100c3c3033f4332
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3851t⟩
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  decide +kernel
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 14949555217
noncomputable def c3852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccbc3e33cccfd00c3c300307cfd
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3852t⟩
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  decide +kernel
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 16229555217
noncomputable def c3853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc33230fbc3e0304cfd00c3c30f007cfd
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3853t⟩
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  decide +kernel
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 17509555217
noncomputable def c3854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc332f0fbc3333f7cfd00c3c300307c32
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3854t⟩
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  decide +kernel
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 18789555217
noncomputable def c3855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0fc332f0fbc3333f7cfd00c3c300307c32
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3855t⟩
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  decide +kernel
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 22629555217
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccbc3e33cccfd00c3c300307cfd
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 869571237
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073cc3f33fcc03330cc00c3c3000303cc
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccbc3e33cf33233f7cfd0cc8f32
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 869571257
noncomputable def c3858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f40c10f07fcc0f30fccc007c0c3fc3ff0f3c0030f0c0cf00fc3ccc
noncomputable def c3858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333cfcfe0ccbc3efff8c323ff7ffd0ff70fd33f7cfdcff7c32
noncomputable def c3858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3858tl c3858tr
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3858t⟩
theorem c3858tl_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tl.values = true := by
  decide +kernel
theorem c3858tr_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tr.values = true := by
  decide +kernel
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3858tl c3858tr (by decide +kernel) c3858tl_closed c3858tr_closed
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 869571277
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f703203070c133f73cc3f30c0c00c3c300f33fcc
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf0fe30cfc33fccbc3e0ccb3323cc80fe
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 869571337
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303cc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfef0fbf3efff8ffdfff4cfdff300c1f3f4332
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 869571357
noncomputable def c3861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c3861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100f07f3cc0ff33ffcc0f333fcccffc3030ccfc33033cc
noncomputable def c3861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c3861tll c3861tlr
noncomputable def c3861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203cc8fcfd3cff4fffd03cf4ff3d3f0f4033d3ccf4f0fd
noncomputable def c3861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffccfffe0c3cc3cf33c3f8fcfe3f0f8f33e3fcf8f3fe
noncomputable def c3861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3861trl c3861trr
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3861t⟩
theorem c3861tll_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861tll.values = true := by
  decide +kernel
theorem c3861tlr_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861tlr.values = true := by
  decide +kernel
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c3861tll c3861tlr (by decide +kernel) c3861tll_closed c3861tlr_closed
theorem c3861trl_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861trl.values = true := by
  decide +kernel
theorem c3861trr_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861trr.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3861trl c3861trr (by decide +kernel) c3861trl_closed c3861trr_closed
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 2) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 869571377
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13f33ccc0f33fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0f833230f8ffdf3f43fdfff433e
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 869571437
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cf3f3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 869571457
noncomputable def c3864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cccfdf3f43323ff3ffc00c3c300ff00c1
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3864t⟩
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  decide +kernel
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 869571477
noncomputable def c3865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfcfef0cfc3ef0c833233f8cfdfff00c10ff0030f0c3c3c3ff3cfd
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3865t⟩
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  decide +kernel
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 869571537
noncomputable def c3866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c3866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc3320f04cfdf3f7c3e
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3866t⟩
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tl.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tr.values = true := by
  decide +kernel
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 869571557
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c1f0f3cfc00c3c300fc03fc
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcfefff8cf3fff4332f3f43fd3ff7c3e
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 869571577
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300cc8f03e03ff800c1000c3f0300cff0f0fd
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 2) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 869579237
noncomputable def c3869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0333ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c3869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1ff300c1f3303cccf330c1
noncomputable def c3869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3869tll c3869tlr
noncomputable def c3869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbffd0ccb3320ff73fdff04cfdf3f4ffd
noncomputable def c3869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fcfbcfe0cfb33e3cfbffe
noncomputable def c3869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3869trl c3869trr
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3869t⟩
theorem c3869tll_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tll.values = true := by
  decide +kernel
theorem c3869tlr_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tlr.values = true := by
  decide +kernel
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3869tll c3869tlr (by decide +kernel) c3869tll_closed c3869tlr_closed
theorem c3869trl_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869trl.values = true := by
  decide +kernel
theorem c3869trr_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869trr.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3869trl c3869trr (by decide +kernel) c3869trl_closed c3869trr_closed
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 869579257
noncomputable def c3870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c3870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc1c0f43c10304cc1f304fc1
noncomputable def c3870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c3870tll c3870tlr
noncomputable def c3870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c8ffdf3f43fdcff7ffd
noncomputable def c3870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333cfcfe0cf8f3efcfbffe
noncomputable def c3870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3870trl c3870trr
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3870t⟩
theorem c3870tll_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tll.values = true := by
  decide +kernel
theorem c3870tlr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tlr.values = true := by
  decide +kernel
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c3870tll c3870tlr (by decide +kernel) c3870tll_closed c3870tlr_closed
theorem c3870trl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870trl.values = true := by
  decide +kernel
theorem c3870trr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870trr.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3870trl c3870trr (by decide +kernel) c3870trl_closed c3870trr_closed
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 869579277
noncomputable def c3871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3033c0c3333cf03fc3c3000c0c3033c3ff0
noncomputable def c3871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcf04fc103070c10f07fc1
noncomputable def c3871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3871tll c3871tlr
noncomputable def c3871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33efccb03ef0f8332cccb0323ff7ffdf0c8f32
noncomputable def c3871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3cffbffefcfb0fef3f8c33
noncomputable def c3871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3871trl c3871trr
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3871t⟩
theorem c3871tll_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tll.values = true := by
  decide +kernel
theorem c3871tlr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tlr.values = true := by
  decide +kernel
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3871tll c3871tlr (by decide +kernel) c3871tll_closed c3871tlr_closed
theorem c3871trl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871trl.values = true := by
  decide +kernel
theorem c3871trr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871trr.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3871trl c3871trr (by decide +kernel) c3871trl_closed c3871trr_closed
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 869579337
noncomputable def c3872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c3872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fcfbcfefffbffd0cc83fd33f7cfd3ff7c3e
noncomputable def c3872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3872tl c3872tr
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3872t⟩
theorem c3872tl_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tl.values = true := by
  decide +kernel
theorem c3872tr_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872tr.values = true := by
  decide +kernel
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3872tl c3872tr (by decide +kernel) c3872tl_closed c3872tr_closed
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 869579357
noncomputable def c3873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d0f07fcc0304c3dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c3873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfef0fbf3efff8ffdfff7cfd03f4cfd0ff4332
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  decide +kernel
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 869579377
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03043c1ffc3c0c00c3c30f3c3ccc
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcff3ef3fbffe30fbc3e3ff7ffd0cc8f3e
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 869579437
noncomputable def c3875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c133f7cfc00c3c30f0f3ffc
noncomputable def c3875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfc3e3ff7ffd0ccbcfe
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tl.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tr.values = true := by
  decide +kernel
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 869579457
noncomputable def c3876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c10f07c3df3f3ffc00c3c30f0f3c01
noncomputable def c3876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcfefff8cf30cc8c3e0ff4ffdfff7c3e
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3876t⟩
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tl.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876tr.values = true := by
  decide +kernel
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 869579477
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fffbc3333cfc3efff7c320ccbcfe
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 869579537
noncomputable def c3878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcfefff8cf3fff4332f3f43fd3ff7c3e
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3878t⟩
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tl.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tr.values = true := by
  decide +kernel
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 869579557
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c133f7cfc00c3c30f0f3ffc
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfc3e3ff7ffd0ccbcfe
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 869579577
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ffbffe33cccfefff4332f0fbcfe
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 869587237
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd3333ccc00c3c30c0300c1
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fe3ccbf32f0fb3fe
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 869587337
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf330fccfc3030c3c30ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ffbcfe0ffbffef0fbffd0ccbcfd0304cfd3ff7f3e
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 869587437
noncomputable def c3883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cf30ff8332f0f8ffe33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3883t⟩
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  decide +kernel
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 869587457
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff8ffefff8cfe0cc8c3ef0fbcfe
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 869587477
noncomputable def c3885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fe0ccbc3e3ff80c133f4cfc00c3c30f3f3cfd
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3885t⟩
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  decide +kernel
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 869587537
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffefff8cf3f0fbcfe33f7cfd0cc83fe
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 869587577
noncomputable def c3887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fe0ccbc3e3ff80c133f4cfc00c3c30f3f3cfd
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3887t⟩
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  decide +kernel
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 5989595217
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8cfdf3f40c100c3c30c304c32
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cff3cc00f00cfc3333cc0cf
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 9829595217
noncomputable def c3889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc00f01fcfc3fcf03cfc0fff0fc3c3ff303c3c3fc30000c3f030fccc0fcf0
noncomputable def c3889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffd030c8f3fd3f3f433fd0fff40f3d3fcf4033d3c0f4fc3d3ccf4f0fd
noncomputable def c3889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3889tll c3889tlr
noncomputable def c3889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc0cf30cccc3f3e3fcf83f330ccf8f03e3f0f8f3f23c3c8fcf23ffc8f33e
noncomputable def c3889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcffff3ff3cfff33c33cf03f3c30cffc33ff30ffc03ffc0fffc3c3ccf
noncomputable def c3889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c3889trl c3889trr
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3889t⟩
theorem c3889tll_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tll.values = true := by
  decide +kernel
theorem c3889tlr_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tlr.values = true := by
  decide +kernel
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3889tll c3889tlr (by decide +kernel) c3889tll_closed c3889tlr_closed
theorem c3889trl_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889trl.values = true := by
  decide +kernel
theorem c3889trr_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889trr.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c3889trl c3889trr (by decide +kernel) c3889trl_closed c3889trr_closed
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 16229595217
noncomputable def c3890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3e33cc3ff33f7cfd00c3c300304332
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3890t⟩
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  decide +kernel
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 18789595217
noncomputable def c3891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33cfc3ff3ffc3ef0c833233f4030f0c00c1f3f7c33
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3891t⟩
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  decide +kernel
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 872643217
noncomputable def c3892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf330fbc3e0304030f004332
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3892t⟩
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 1) c3892t.values = true := by
  decide +kernel
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 875843217
noncomputable def c3893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3f0fbc33f0c80300304332
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3893t⟩
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  decide +kernel
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 879043217
noncomputable def c3894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3f0fbc33f0c80300304332
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3894t⟩
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  decide +kernel
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 885443237
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff32ccc8f32f0f80c1c304ccc00c300cf330332
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 885451257
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff32ccc8f32f0fb0c1c037ccc00c0ccc0304332
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 885459257
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c30700d00c800100c0cccf3300c1
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc3e
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 885467257
noncomputable def c3898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb00d00c80c100c0cccf3330c1
noncomputable def c3898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c3898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3898tl c3898tr
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3898t⟩
theorem c3898tl_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tl.values = true := by
  decide +kernel
theorem c3898tr_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898tr.values = true := by
  decide +kernel
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3898tl c3898tr (by decide +kernel) c3898tl_closed c3898tr_closed
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 885475257
noncomputable def c3899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb00d30c80c100c0cccf3330c1
noncomputable def c3899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8033
noncomputable def c3899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3899tl c3899tr
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3899t⟩
theorem c3899tl_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tl.values = true := by
  decide +kernel
theorem c3899tr_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tr.values = true := by
  decide +kernel
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3899tl c3899tr (by decide +kernel) c3899tl_closed c3899tr_closed
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 885491257
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cf30334332f0f80c1c03433000c0c30333330d
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 885499257
noncomputable def c3901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340c10f0700d3f30c0100c00f03330f01
noncomputable def c3901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cfc3ecf3433200fbf3e
noncomputable def c3901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3901tl c3901tr
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901tl_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tl.values = true := by
  decide +kernel
theorem c3901tr_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901tr.values = true := by
  decide +kernel
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3901tl c3901tr (by decide +kernel) c3901tl_closed c3901tr_closed
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 885507257
noncomputable def c3902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e030700d00c0cccf330c32
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3902t⟩
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  decide +kernel
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 885515257
noncomputable def c3903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc332f0f8c33030700d00c0cccf333c32
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3903t⟩
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  decide +kernel
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 885531257
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c303033001
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ef0cccf3ccc8f3230cbc320ccbf32
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 885539257
noncomputable def c3905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf004f01ff33ccc3f30c01c333cf003330f000c00f033c0ccc
noncomputable def c3905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf703dff0403d30f43c1cf04cc103070c1f304fc1
noncomputable def c3905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c3905tll c3905tlr
noncomputable def c3905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc83323ff7ffdcccbcfd0ff70fd3cf7f3d33f73fd
noncomputable def c3905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3f3fbffef3cf33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c3905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3905trl c3905trr
noncomputable def c3905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c3905tl c3905tr
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3905t⟩
theorem c3905tll_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tll.values = true := by
  decide +kernel
theorem c3905tlr_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tlr.values = true := by
  decide +kernel
theorem c3905tl_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c3905tll c3905tlr (by decide +kernel) c3905tll_closed c3905tlr_closed
theorem c3905trl_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905trl.values = true := by
  decide +kernel
theorem c3905trr_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905trr.values = true := by
  decide +kernel
theorem c3905tr_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3905trl c3905trr (by decide +kernel) c3905trl_closed c3905trr_closed
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c3905tl c3905tr (by decide +kernel) c3905tl_closed c3905tr_closed
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 885547257
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff32ccc8f32f0fbc32c0f4c3203040303333cccc304332
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 885555257
noncomputable def c3907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc3e3ccbf3230cc332c0f7c3203040303333cccc307332
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3907t⟩
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  decide +kernel
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 885571257
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfc3e0ff73fd0ccbcfe
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 885579257
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf43c13f0703d3f300c100c00f03330cc1
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc33ecff4332f0fbf3e
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 885595257
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e0304030333303d
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 885451277
noncomputable def c3911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf043cd0f30fcc0304ff00330cf000c00f00fc0ccc
noncomputable def c3911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3fecffbffe03fb0fe00fb03ef0fbcfe
noncomputable def c3911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3911tl c3911tr
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911tl_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tl.values = true := by
  decide +kernel
theorem c3911tr_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911tr.values = true := by
  decide +kernel
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3911tl c3911tr (by decide +kernel) c3911tl_closed c3911tr_closed
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 885459277
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34fcdc33400d03343cd0307ccc0007cf000c0cf033330c1
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33c0fbc3ef0cf3323ccbc3200cb0320ccbf32
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 885467277
noncomputable def c3913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c10f043cd3fc0ccc00c0cf00fc0fcc
noncomputable def c3913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cffbffe33cfcfef0f80fec3f83fe
noncomputable def c3913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3913tl c3913tr
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913tl_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tl.values = true := by
  decide +kernel
theorem c3913tr_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tr.values = true := by
  decide +kernel
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3913tl c3913tr (by decide +kernel) c3913tl_closed c3913tr_closed
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 885491277
noncomputable def c3914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f300c10f34ff000c033033c0ccc
noncomputable def c3914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cffbffe33cf0fef0fb33efcfbcfe
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tl.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914tr.values = true := by
  decide +kernel
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 885507277
noncomputable def c3915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cfcfef0fb0fecff833203043cd333003033c0ff03f3303e
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3915t⟩
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  decide +kernel
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 885531277
noncomputable def c3916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccb03ef0f80c100c0cf033303fd
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  decide +kernel
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 885539277
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d03043c1ff33ccc3f33c010330ff0ffc0cf000c00f0f3c0ccc
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3f3fbc3ec3fb3fec0f833200f8ffdf3f43fdfff4c3e
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 885547277
noncomputable def c3918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0cc8fcc03043c13fc0ccc00c0cf00fc03cc
noncomputable def c3918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tl.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tr.values = true := by
  decide +kernel
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 885571277
noncomputable def c3919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfcfec0fbc3ec3fb3fe
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tl.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tr.values = true := by
  decide +kernel
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 885579277
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04ccc00c0cf03fc0fcc
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfcfec0fbc3ec3fb3fe
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 885595277
noncomputable def c3921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb03e03043c10ff4ccc0f303f000c0cf03fc0fcc
noncomputable def c3921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccffefff8cf3f3f83fe03fb0fe33fb3fe
noncomputable def c3921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3921tl c3921tr
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921tl_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tl.values = true := by
  decide +kernel
theorem c3921tr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tr.values = true := by
  decide +kernel
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3921tl c3921tr (by decide +kernel) c3921tl_closed c3921tr_closed
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 2165443297
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03fc3e3ccbf3233cf0c10ccbccc00c0ccc0307332
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 3445443297
noncomputable def c3923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c304032c0c800100c0cccf3300c1
noncomputable def c3923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cccf3f3cfc3eccc8f32fcc8c33
noncomputable def c3923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3923tl c3923tr
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3923t⟩
theorem c3923tl_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tl.values = true := by
  decide +kernel
theorem c3923tr_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923tr.values = true := by
  decide +kernel
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3923tl c3923tr (by decide +kernel) c3923tl_closed c3923tr_closed
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 4725443297
noncomputable def c3924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c80c100c0cccf3330c1
noncomputable def c3924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3ccc333ccbf32f0fbc33
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3924t⟩
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  decide +kernel
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 9845443297
noncomputable def c3925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c10f043323f30c0100c00f03330f01
noncomputable def c3925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccf3fcfbcfefff8ff3
noncomputable def c3925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3925tl c3925tr
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925tl_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tl.values = true := by
  decide +kernel
theorem c3925tr_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925tr.values = true := by
  decide +kernel
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3925tl c3925tr (by decide +kernel) c3925tl_closed c3925tr_closed
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 11125443297
noncomputable def c3926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3c03c332f0fbc330304c3200c0cccf333c32
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3926t⟩
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  decide +kernel
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 22645443297
noncomputable def c3927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83c13f043323f300c100c00f03330cc1
noncomputable def c3927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fccf3fcfbcfefff8ff3
noncomputable def c3927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3927tl c3927tr
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927tl_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tl.values = true := by
  decide +kernel
theorem c3927tr_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tr.values = true := by
  decide +kernel
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3927tl c3927tr (by decide +kernel) c3927tl_closed c3927tr_closed
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 23925443297
noncomputable def c3928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe3fc8cf20fcbc3e0f04fcc0304ccc00c03f00f30332
noncomputable def c3928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03ff03ff0fccf33ffbffe3fcf0ff
noncomputable def c3928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3928tl c3928tr
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928tl_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tl.values = true := by
  decide +kernel
theorem c3928tr_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928tr.values = true := by
  decide +kernel
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3928tl c3928tr (by decide +kernel) c3928tl_closed c3928tr_closed
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 885443337
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3efcf80c100c030c3330332
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 885451357
noncomputable def c3930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8332f0fbffe0f04fcc03043f000c00f0333030d
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  decide +kernel
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 885459357
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e0304030333030d
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 885491357
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3efcf830d00c0ccc0304332
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 885499357
noncomputable def c3933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da0ada4f5af882b693d000f5b4b0d40005a5891d00018962474003cb12c3500012c48804000000320100009b48805f178015b2c00000000600ed78015b2c000e0026cd0000013691d
noncomputable def c3933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18910e08076800048e00000190e08ed7cb12c457c5f2c4b1140005a443823b5f5b4b115af8e25893d8be389624f62f8da5893d01db69624f5af8da5893d01db89624f5f17d6d2c45
noncomputable def c3933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403171264829) c3933tll c3933tlr
noncomputable def c3933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8be38961f29af58000ad601db8961f29af8da587ca8be36961f29af8e2587ca8be20ad9f2807682b67ca6be20ad9f29af881367ca8bd60002a9807681367ca8be204d9f28076da587ca
noncomputable def c3933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b5f2c4a38df17cb128e33b5f5b4a38ced7a6d28e37c5e9b4a38df17d6d28e33b5e005576ced780095db7c5e002576c003d6d2693000e000da4c003a6d2693000f2c49a4df1780155db
noncomputable def c3933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2402363116246) c3933trl c3933trr
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852607302310) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18962d2c02b6026c005658956d24da400240018000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c3933t⟩
theorem c3933tll_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tll.values = true := by
  decide +kernel
theorem c3933tlr_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tlr.values = true := by
  decide +kernel
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403171264829) c3933tll c3933tlr (by decide +kernel) c3933tll_closed c3933tlr_closed
theorem c3933trl_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933trl.values = true := by
  decide +kernel
theorem c3933trr_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933trr.values = true := by
  decide +kernel
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2402363116246) c3933trl c3933trr (by decide +kernel) c3933trl_closed c3933trr_closed
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 2) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852607302310) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 885531357
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff4332f0f80c100c0cf0333033d
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 885539357
noncomputable def c3935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc10f04fcc00c00f033300c1
noncomputable def c3935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cff3e0ccbc3e0cfbcfe
noncomputable def c3935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3935tl c3935tr
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935tl_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tl.values = true := by
  decide +kernel
theorem c3935tr_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935tr.values = true := by
  decide +kernel
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3935tl c3935tr (by decide +kernel) c3935tl_closed c3935tr_closed
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 885555357
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e0304030333033d
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 885571357
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3fbc3efcfbffe0cf40c10f04ccc00c00f03f30332
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 885579357
noncomputable def c3938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3efcf833d00c0ccc0304332
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3938t⟩
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  decide +kernel
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 885443377
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f833efcfbffe0cc80c10f04ccc00c00f03f33c3e
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 2165443397
noncomputable def c3940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc30ffffbc3ef3f8cf30f04fcc03043f000c00f03330332
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3940t⟩
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  decide +kernel
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 3445443397
noncomputable def c3941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30ff0f8cf303040303330332
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3941t⟩
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  decide +kernel
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 4725443397
noncomputable def c3942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb33203070c100c0cccf333032
noncomputable def c3942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cccf3c3cbc3e30cfcf3
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3942t⟩
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  decide +kernel
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 8565443397
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3e33cc33200c0ccc0307c3e
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
