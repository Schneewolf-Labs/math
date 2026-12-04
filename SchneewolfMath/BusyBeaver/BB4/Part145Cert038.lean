import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3005M : Machine 4 := unpackMachine4 808788477
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8c33cffb0320ff8ffe33f40f1c3c4c0c00c3c30f0c7cfd
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 811988477
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fef0f8cfef3fb3fe
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 5890396477
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00ccc33003f0cf
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 8450396477
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f103c330f0c33c30300c00c30000c000c3f030c0033030c
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f33cfcc0cc300f0c33c03f2c0fc8c0323c3f40032003c83033
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 18690396477
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 1032708477
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c400d3f3003103c70cc0f30c0c00c0c3003333cc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3033b0ce30cf3323ccb032c3340320cc800e
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 1032716477
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32815530000e0571350e176d0c4de385d4d00550e176d055300000a040550009a1cc4d40026870002800050c000000006029828000180562600014300578e17534
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa801c2f8e6aa0070be39bd401c3178aa380004839a8e000120caaa0000c269aa80003098055000038256270bb5ea5eac00039c1c4d40000e08af50070c5e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741267369) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c2e01c00018000), (unpackWindows 13 3 5 0x2a987ab13550aaa2b13c4de02bf1354dea2bd402a80028000), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741267369) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 1032772477
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc00c43ccc330cccf3333cc
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3012tll c3012tlr
noncomputable def c3012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c3012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00efff703200380ce
noncomputable def c3012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3012trl c3012trr
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012trl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012trl.values = true := by
  decide +kernel
theorem c3012trr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012trr.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3012trl c3012trr (by decide +kernel) c3012trl_closed c3012trr_closed
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 1032780477
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f103330cc00c0c303030ccc
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c800ec0380fdcfc4ff1ffc70fd
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 1039044477
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330cccf330c0c00c00f0c3c00cc
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33003b00e00cfff10fc73f13fc7032
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 1045444477
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe30cfcf1c3c4cf1c0c80ccc330c0c00c3030f0300f1
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 1048772477
noncomputable def c3016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3fc3ff03033cf00fc3c3000c0c3033c33f0
noncomputable def c3016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc703130c7c313f33fccf3303cccf30031
noncomputable def c3016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3016tll c3016tlr
noncomputable def c3016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff103f70fd0fc73f1fcc40f1c3c4ff1
noncomputable def c3016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce30cc0cec3383cec0c800ecff4ffdfff700e
noncomputable def c3016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3016trl c3016trr
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3016t⟩
theorem c3016tll_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tll.values = true := by
  decide +kernel
theorem c3016tlr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tlr.values = true := by
  decide +kernel
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3016tll c3016tlr (by decide +kernel) c3016tll_closed c3016tlr_closed
theorem c3016trl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016trl.values = true := by
  decide +kernel
theorem c3016trr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016trr.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3016trl c3016trr (by decide +kernel) c3016trl_closed c3016trr_closed
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 1048780477
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc333cf000c0c30f0c3ff0
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc70313f33fcc00c4c31
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc40fd
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3800e3ff7ffdc0cb00e
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 1055052477
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cccc330ccc03c7cf030330f000c00f033c00cc
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033003b00ec0ccfcdff343cd3fc7ff1cf37032
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 1055060477
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc40313333ccc03c40ccf3c0c0cc3c003030c00f033c30cc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c03b03200380333f343cdcf340cdffc400dc337fcd
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 1055068477
noncomputable def c3020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303c0c00330c0cc033c03cf0000c000f00c3c0300c
noncomputable def c3020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0038cc3230cc8000e00fc403cd0f330c3cc003c4c032
noncomputable def c3020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c3020tll c3020tlr
noncomputable def c3020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00ce0333b0ccec0c38c30e0303b0c0e3303800ce
noncomputable def c3020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ccc333ccccf30f30f0cf3c330c0cf3033330cc0333
noncomputable def c3020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3020trl c3020trr
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c3020t⟩
theorem c3020tll_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tll.values = true := by
  decide +kernel
theorem c3020tlr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tlr.values = true := by
  decide +kernel
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c3020tll c3020tlr (by decide +kernel) c3020tll_closed c3020tlr_closed
theorem c3020trl_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020trl.values = true := by
  decide +kernel
theorem c3020trr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020trr.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3020trl c3020trr (by decide +kernel) c3020trl_closed c3020trr_closed
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 1055100477
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cf3033300c803cd03f37000e03cc4300c3033033f0000c030f00ffc000f1
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 1055108477
noncomputable def c3022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303c0c00330c0cc033c03cf0000c000f00c3c0300c
noncomputable def c3022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8c032330c80f32003c403f10f3300fcc33f3003cd
noncomputable def c3022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c3022tll c3022tlr
noncomputable def c3022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf0e00f3b03cec3038cc0ec0038c00e0303b0f0e
noncomputable def c3022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcccf33cfccc33f30f0cf3c330c0cf3033330cc0f33
noncomputable def c3022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3022trl c3022trr
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3022t⟩
theorem c3022tll_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tll.values = true := by
  decide +kernel
theorem c3022tlr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tlr.values = true := by
  decide +kernel
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c3022tll c3022tlr (by decide +kernel) c3022tll_closed c3022tlr_closed
theorem c3022trl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trl.values = true := by
  decide +kernel
theorem c3022trr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trr.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3022trl c3022trr (by decide +kernel) c3022trl_closed c3022trr_closed
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 1055116477
noncomputable def c3023tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c0303c0c003300cf0000c000f00c3c03cf0
noncomputable def c3023tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3200f34c032330c800f1333303ccc33f3003f1
noncomputable def c3023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3023tll c3023tlr
noncomputable def c3023trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3c38cf0ec0f3b0c0ec0038c00e03038cc0e
noncomputable def c3023trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f303ccccf33cfccc3c330c0cf3033330cf3c33
noncomputable def c3023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3023trl c3023trr
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3023t⟩
theorem c3023tll_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tll.values = true := by
  decide +kernel
theorem c3023tlr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tlr.values = true := by
  decide +kernel
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3023tll c3023tlr (by decide +kernel) c3023tll_closed c3023tlr_closed
theorem c3023trl_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023trl.values = true := by
  decide +kernel
theorem c3023trr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023trr.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3023trl c3023trr (by decide +kernel) c3023trl_closed c3023trr_closed
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 1055132477
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cccc330ccc03c7cf030330f000c00f033c00cc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033003b00ec0ccffdfff43fd3fc7ff1cff7032
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1055140477
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7c313333ccc03c40ccf3c0c0cc3c0030f0c00f033c30cc
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c03b03200380333ff43fdcff4cfdffc7c3df3f7ffd
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1055172477
noncomputable def c3026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc0f330c3cc03330c0cc0c330cccc0f0300ff00c03030f0000c000f00f3c000cc
noncomputable def c3026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0e0303b0c0ec0038cf3200038c00e330c803fd300c803f10ff3000f103fc4c332
noncomputable def c3026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c3026tll c3026tlr
noncomputable def c3026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03333f38003330f38cccec0f3b0fce30338cf0ec03380f0ec0c38c30ec3c3b0cce
noncomputable def c3026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3cf3cf33f3cfccccf330fccf30f30cccf3c3330ccccc33cc0cc0c330f0cf3333
noncomputable def c3026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c3026trl c3026trr
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3026t⟩
theorem c3026tll_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tll.values = true := by
  decide +kernel
theorem c3026tlr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlr.values = true := by
  decide +kernel
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c3026tll c3026tlr (by decide +kernel) c3026tll_closed c3026tlr_closed
theorem c3026trl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trl.values = true := by
  decide +kernel
theorem c3026trr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trr.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c3026trl c3026trr (by decide +kernel) c3026trl_closed c3026trr_closed
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1055180477
noncomputable def c3027tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc3333000cc3033030cc0f3c0300c000c000f00c3c03c0c
noncomputable def c3027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xec0038c032330c8c33200fc40ff130f3033cc003c403fd
noncomputable def c3027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c3027tll c3027tlr
noncomputable def c3027trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce000cf00ce3033b0cce00c3b030e0303b0c0e33038c30e
noncomputable def c3027trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3cf3ccc3330cccf3333330cc3c330c0cf3033030cf3c33
noncomputable def c3027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3027trl c3027trr
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c3027t⟩
theorem c3027tll_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tll.values = true := by
  decide +kernel
theorem c3027tlr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tlr.values = true := by
  decide +kernel
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c3027tll c3027tlr (by decide +kernel) c3027tll_closed c3027tlr_closed
theorem c3027trl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027trl.values = true := by
  decide +kernel
theorem c3027trr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027trr.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3027trl c3027trr (by decide +kernel) c3027trl_closed c3027trr_closed
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1055196477
noncomputable def c3028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30c3cc0cf30cccc0c3300ccc0f33000cc0c0303c0c0f3c00030003c030f003fc0c0cc
noncomputable def c3028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ec3038cc0e30038000ec00380c0e30cc8c032330c80ff1003c403f100ff4cf32
noncomputable def c3028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3028tll c3028tlr
noncomputable def c3028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033000ccc033c3f3b03ce30f38cfcec333b00ce3033b0f0e30c380f0e33c38ccce
noncomputable def c3028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc0ff3cc3cc3f33cfccf3cf3cccccc3330cccc3c33030cccc33cf0cccf33
noncomputable def c3028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3028trl c3028trr
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3028t⟩
theorem c3028tll_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tll.values = true := by
  decide +kernel
theorem c3028tlr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tlr.values = true := by
  decide +kernel
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3028tll c3028tlr (by decide +kernel) c3028tll_closed c3028tlr_closed
theorem c3028trl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trl.values = true := by
  decide +kernel
theorem c3028trr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trr.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3028trl c3028trr (by decide +kernel) c3028trl_closed c3028trr_closed
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 1061508477
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103373cc3f300f103330cc00c0c3030303cc
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 1061516477
noncomputable def c3030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaade1edac82ab6000eb800550009b1c000b5c3d430000570f814000a3c3daa0002800050c000ad92543000036491800000000060156d800018000015c3c6000028f0f50c
noncomputable def c3030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1248ca0400061e32812ab75ad6b8010dd6b5ae00000000ca0410d8eb5ae02ab6dad6b8010dbdb5ae0043601d6b80aadbdb5ae02ab63ad6b8010db6b5ae0
noncomputable def c3030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768800992) c3030tll c3030tlr
noncomputable def c3030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553db2da6015401e36f8055000038201555ad71b400856b5c6d2aac00036980080eb5c6d0154dad71b40553db5c6d2aac000f1b40550075c6d01543ad71b400836b5c6d
noncomputable def c3030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ae1f0c05500787db000a3ae1eac002b6b87ab000b5ae1eac00856b8dbe2a8e000120c00836b8dbe00203ae36f805536b8dbe01555ae36f80003db2483
noncomputable def c3030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832451006) c3030trl c3030trr
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102684949) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad70dae075c0078ad6adad475abdb500eaf6cab878f0fc3dad9240018000), (unpackWindows 5 3 5 0x1556002002a80028000), c3030t⟩
theorem c3030tll_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tll.values = true := by
  decide +kernel
theorem c3030tlr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tlr.values = true := by
  decide +kernel
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768800992) c3030tll c3030tlr (by decide +kernel) c3030tll_closed c3030tlr_closed
theorem c3030trl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trl.values = true := by
  decide +kernel
theorem c3030trr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trr.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832451006) c3030trl c3030trr (by decide +kernel) c3030trl_closed c3030trr_closed
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102684949) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1061572477
noncomputable def c3031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff030333f000c0c300fc0ff0
noncomputable def c3031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c3031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3031tll c3031tlr
noncomputable def c3031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdcfc4ff1ffc70fd
noncomputable def c3031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3031trl c3031trr
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031tll_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tll.values = true := by
  decide +kernel
theorem c3031tlr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tlr.values = true := by
  decide +kernel
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3031tll c3031tlr (by decide +kernel) c3031tll_closed c3031tlr_closed
theorem c3031trl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trl.values = true := by
  decide +kernel
theorem c3031trr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trr.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3031trl c3031trr (by decide +kernel) c3031trl_closed c3031trr_closed
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1061580477
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c0c3030330cc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f80fdcfc4ff1ffc70fd
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1061596477
noncomputable def c3033tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x50dd44f2800014f4c92830014a0002581c7972800096070000500000a0c0000000000c00a6210000030000000f4c90c00d79700000a0c
noncomputable def c3033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d44f4c5400000000c501000013243140452a17513d44c2a150f75168d1a8543dd45a348543400dd791146a17513d474
noncomputable def c3033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237043772051240) c3033tll c3033tlr
noncomputable def c3033trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2a150375134f97298000021260052913d38499e5ca0000070214a600003761572980000dd850052800001c08529800002126
noncomputable def c3033trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8543513dd45ec014a003751637972800dd458d7287000009038546913dd8519435e0000d77614a1c0000240c000044f4c903
noncomputable def c3033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 466553939447102) c3033trl c3033trr
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355547946933597) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x44f7400dd44f4c37517513cf4c90000c0000), (unpackWindows 14 3 6 0x51a8452a150d7a151a5ca60529835e5da8542a152150d79728014a000140000), c3033t⟩
theorem c3033tll_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tll.values = true := by
  decide +kernel
theorem c3033tlr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tlr.values = true := by
  decide +kernel
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237043772051240) c3033tll c3033tlr (by decide +kernel) c3033tll_closed c3033tlr_closed
theorem c3033trl_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033trl.values = true := by
  decide +kernel
theorem c3033trr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033trr.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 466553939447102) c3033trl c3033trr (by decide +kernel) c3033trl_closed c3033trr_closed
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355547946933597) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1064708477
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f0300cc00c3c3030330cc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ccf8f3efcf803e3337ccdc0c833e
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1064772477
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03e03f8cfdc3c4c3dc0c8c310f333cc0330030f0c0c0cc3300f1
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1064780477
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c7fcc30c70f1f3330cc3330c0c00c3c300330fcc
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3fb3fe00fbffdc0cb03ecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1064788477
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3300f8cfdc0c83fe03c70cc30c4c0c00c3c3003330f1
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1077452477
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cffcdc0c803e0f373cdcfc4ff1ffc4fcd
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1077460477
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1f3330cc33300313030cf0f3c00f000c0c30c3c00cc
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c8fcdff3403e0f340cdc337ff1cfc4ff100373cd
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1077468477
noncomputable def c3040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c3040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc30300ccc333ccc
noncomputable def c3040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3040tll c3040tlr
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fe00fb03ec3fbfcdcf34fcdffc43f1cfc4ff10f37032
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3040t⟩
theorem c3040tll_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tll.values = true := by
  decide +kernel
theorem c3040tlr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tlr.values = true := by
  decide +kernel
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3040tll c3040tlr (by decide +kernel) c3040tll_closed c3040tlr_closed
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1077500477
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3300c31303303ff00c030f0cc3f3c0f0f00f3c0c0f0000c03f300c3c033f0
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3ecc0cf003e03f34c032f00f80ccd00f3433f103cc400f103c3433cd
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1077508477
noncomputable def c3042tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fcf00cfc00ff03c3c00cf0000c0c0f00c3c03cf0
noncomputable def c3042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40fcc0ff3000f10f330fccc3033030cc3c33033cc
noncomputable def c3042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3042tll c3042tlr
noncomputable def c3042trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfb003e300fbc03e03f34c03203fc403cd0cf340f32
noncomputable def c3042trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcccffecc0cc33f300ff8c3fef3cf8c0fe333f80ffe
noncomputable def c3042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c3042trl c3042trr
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3042t⟩
theorem c3042tll_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tll.values = true := by
  decide +kernel
theorem c3042tlr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tlr.values = true := by
  decide +kernel
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3042tll c3042tlr (by decide +kernel) c3042tll_closed c3042tlr_closed
theorem c3042trl_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042trl.values = true := by
  decide +kernel
theorem c3042trr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042trr.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c3042trl c3042trr (by decide +kernel) c3042trl_closed c3042trr_closed
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1077532477
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cfffdc0c803e0ff73fdcfc4ff1ffc4ffd
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 1077540477
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1f3330cc3333c313030cf0f3c00f000c3c30c3c00cc
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c8ffdfff403e0ff4cfdf3f7ff1cfc4ff1f0f73fd
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 1077548477
noncomputable def c3045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43ccc330cccf3333cc
noncomputable def c3045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3045tll c3045tlr
noncomputable def c3045trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3ff7ffdc0c83fdcfc4ff1ffc73fd
noncomputable def c3045trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c3045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3045trl c3045trr
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3045t⟩
theorem c3045tll_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tll.values = true := by
  decide +kernel
theorem c3045tlr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tlr.values = true := by
  decide +kernel
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3045tll c3045tlr (by decide +kernel) c3045tll_closed c3045tlr_closed
theorem c3045trl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045trl.values = true := by
  decide +kernel
theorem c3045trr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045trr.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3045trl c3045trr (by decide +kernel) c3045trl_closed c3045trr_closed
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 1077572477
noncomputable def c3046tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3046tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c3046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c3046tll c3046tlr
noncomputable def c3046trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4ff1c3c43f1cfc7ff1
noncomputable def c3046trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3046trl c3046trr
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046tll_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tll.values = true := by
  decide +kernel
theorem c3046tlr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tlr.values = true := by
  decide +kernel
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c3046tll c3046tlr (by decide +kernel) c3046tll_closed c3046tlr_closed
theorem c3046trl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046trl.values = true := by
  decide +kernel
theorem c3046trr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046trr.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3046trl c3046trr (by decide +kernel) c3046trl_closed c3046trr_closed
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 1077580477
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc33300ccc333cccffc3cf03fc30f000c00f033c0c0c
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c0fb03200fb0fe3ff43fdcff4ff10fc73f1ffc7ffd
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 12603844477
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c800f100fc4c03200330c0cc000c000f00c03030cc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f3c03c000f3003c300f000cc3033000fb003e300fb3033
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 25403844477
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003e03fc83ff2303c80ff1300c833f20ff3033cc03f30300c000c00ff03033000f1
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffcc0ff3c3fcf3ff03fcf30330cfcc0ffe00ff8c3fe33ffb303f
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 1087052477
noncomputable def c3050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3050tll c3050tlr
noncomputable def c3050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cf34fcdff3403e
noncomputable def c3050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3050trl c3050trr
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3050t⟩
theorem c3050tll_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tll.values = true := by
  decide +kernel
theorem c3050tlr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tlr.values = true := by
  decide +kernel
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3050tll c3050tlr (by decide +kernel) c3050tll_closed c3050tlr_closed
theorem c3050trl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trl.values = true := by
  decide +kernel
theorem c3050trr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trr.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3050trl c3050trr (by decide +kernel) c3050trl_closed c3050trr_closed
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 1087060477
noncomputable def c3051tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330c0c03330cccfc0ff000c0c300fc3ff0
noncomputable def c3051tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff100c40f1cf30fccff330f1
noncomputable def c3051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3051tll c3051tlr
noncomputable def c3051trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03200fb03ecf34fcd03370cd0f37fcd
noncomputable def c3051trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff8c3303cfcf3
noncomputable def c3051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3051trl c3051trr
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3051t⟩
theorem c3051tll_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tll.values = true := by
  decide +kernel
theorem c3051tlr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tlr.values = true := by
  decide +kernel
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3051tll c3051tlr (by decide +kernel) c3051tll_closed c3051tlr_closed
theorem c3051trl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051trl.values = true := by
  decide +kernel
theorem c3051trr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051trr.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3051trl c3051trr (by decide +kernel) c3051trl_closed c3051trr_closed
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 1087068477
noncomputable def c3052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3052tll c3052tlr
noncomputable def c3052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cf34fcdff3403e
noncomputable def c3052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3052trl c3052trr
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3052t⟩
theorem c3052tll_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tll.values = true := by
  decide +kernel
theorem c3052tlr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tlr.values = true := by
  decide +kernel
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3052tll c3052tlr (by decide +kernel) c3052tll_closed c3052tlr_closed
theorem c3052trl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trl.values = true := by
  decide +kernel
theorem c3052trr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trr.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3052trl c3052trr (by decide +kernel) c3052trl_closed c3052trr_closed
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 1087100477
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0ccc0f303f34c032c00f8c0cc03cc43ff0000c033f00c03000f1
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1087108477
noncomputable def c3054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34c0320ff3000f103fc4c0cc0cf300ff0000c033f00c0300fcc
noncomputable def c3054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcf3033303cc33f330ff80ffec00f8c0fe00ff8cffe
noncomputable def c3054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3054tl c3054tr
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3054t⟩
theorem c3054tl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tl.values = true := by
  decide +kernel
theorem c3054tr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tr.values = true := by
  decide +kernel
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3054tl c3054tr (by decide +kernel) c3054tl_closed c3054tr_closed
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 1087116477
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3033030cc0f3300ff0000c00cf00cfc0300c
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f80fcd300c803f103f303fcc003c40ff1
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe00ff8c3fe03ff80cfe33cf800fe303f8ccfe
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3cf303cccc0f30c3cc03f3
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 1087132477
noncomputable def c3056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3056tll c3056tlr
noncomputable def c3056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3056trl c3056trr
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3056t⟩
theorem c3056tll_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tll.values = true := by
  decide +kernel
theorem c3056tlr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tlr.values = true := by
  decide +kernel
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3056tll c3056tlr (by decide +kernel) c3056tll_closed c3056tlr_closed
theorem c3056trl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056trl.values = true := by
  decide +kernel
theorem c3056trr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056trr.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3056trl c3056trr (by decide +kernel) c3056trl_closed c3056trr_closed
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 1087140477
noncomputable def c3057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330c0c03330cccfc0ff000c3c300fc3ff0
noncomputable def c3057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f0c40f1cf30fccff330f1
noncomputable def c3057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3057tll c3057tlr
noncomputable def c3057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c3057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff8c3303cfcf3
noncomputable def c3057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3057trl c3057trr
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3057t⟩
theorem c3057tll_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tll.values = true := by
  decide +kernel
theorem c3057tlr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tlr.values = true := by
  decide +kernel
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3057tll c3057tlr (by decide +kernel) c3057tll_closed c3057tlr_closed
theorem c3057trl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trl.values = true := by
  decide +kernel
theorem c3057trr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trr.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3057trl c3057trr (by decide +kernel) c3057trl_closed c3057trr_closed
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 1087172477
noncomputable def c3058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3058tll c3058tlr
noncomputable def c3058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3058trl c3058trr
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3058t⟩
theorem c3058tll_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tll.values = true := by
  decide +kernel
theorem c3058tlr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tlr.values = true := by
  decide +kernel
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3058tll c3058tlr (by decide +kernel) c3058tll_closed c3058tlr_closed
theorem c3058trl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058trl.values = true := by
  decide +kernel
theorem c3058trr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058trr.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3058trl c3058trr (by decide +kernel) c3058trl_closed c3058trr_closed
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 1087180477
noncomputable def c3059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3059tll c3059tlr
noncomputable def c3059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3059trl c3059trr
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3059t⟩
theorem c3059tll_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tll.values = true := by
  decide +kernel
theorem c3059tlr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tlr.values = true := by
  decide +kernel
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3059tll c3059tlr (by decide +kernel) c3059tll_closed c3059tlr_closed
theorem c3059trl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trl.values = true := by
  decide +kernel
theorem c3059trr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trr.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3059trl c3059trr (by decide +kernel) c3059trl_closed c3059trr_closed
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1087196477
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff103ff40fcc0ff3000f10c030c0cc000c033f003fc033cc
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcf3033303cc33f330ff80ffec00f8c0fe00ff8cffe
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1141468477
noncomputable def c3061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c3061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fcc3030cccf333fcc
noncomputable def c3061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3061tll c3061tlr
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fe00fb03ec3fbfcdcf34fcdc334ff1ffc40cd0f37032
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3061t⟩
theorem c3061tll_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tll.values = true := by
  decide +kernel
theorem c3061tlr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tlr.values = true := by
  decide +kernel
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3061tll c3061tlr (by decide +kernel) c3061tll_closed c3061tlr_closed
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 1151068477
noncomputable def c3062tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c0c0c3330fcc
noncomputable def c3062tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c3062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3062tll c3062tlr
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fccc330ffb3fe03fb03200fb03ec3f80f3
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3062t⟩
theorem c3062tll_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tll.values = true := by
  decide +kernel
theorem c3062tlr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tlr.values = true := by
  decide +kernel
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3062tll c3062tlr (by decide +kernel) c3062tll_closed c3062tlr_closed
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 3650292477
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3cc0f2333cb303303334cccd033c4ccf130334c032
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 4930292477
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4330c003c73330000c003300ccc0300c
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3033cc03cc0f203334cccd300c8ccf2
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 8770292477
noncomputable def c3065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c3030f3000c0330ccc3f30
noncomputable def c3065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f1cc30f0cfc330f1
noncomputable def c3065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3065tll c3065tlr
noncomputable def c3065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032f3343cdcf37032
noncomputable def c3065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c3065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3065trl c3065trr
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3065t⟩
theorem c3065tll_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tll.values = true := by
  decide +kernel
theorem c3065tlr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tlr.values = true := by
  decide +kernel
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3065tll c3065tlr (by decide +kernel) c3065tll_closed c3065tlr_closed
theorem c3065trl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065trl.values = true := by
  decide +kernel
theorem c3065trr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065trr.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3065trl c3065trr (by decide +kernel) c3065trl_closed c3065trr_closed
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 10050292477
noncomputable def c3066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030f30fcc0c0cf0c033000c303030c3330
noncomputable def c3066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37cf1003700d03c70f1cc30f0cfc30cf1
noncomputable def c3066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3066tll c3066tlr
noncomputable def c3066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032ccc80f2f3343cd03370cd33373cd
noncomputable def c3066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c3066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3066trl c3066trr
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066tll_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tll.values = true := by
  decide +kernel
theorem c3066tlr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tlr.values = true := by
  decide +kernel
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3066tll c3066tlr (by decide +kernel) c3066tll_closed c3066tlr_closed
theorem c3066trl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066trl.values = true := by
  decide +kernel
theorem c3066trr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066trr.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3066trl c3066trr (by decide +kernel) c3066trl_closed c3066trr_closed
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 12610292477
noncomputable def c3067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33c0c0c3330c3cc3f3000c0330ccc0c0c
noncomputable def c3067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c40cd03c70f133c70cd
noncomputable def c3067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3067tll c3067tlr
noncomputable def c3067trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf03330cfc330fcb3f2ccc80f2c3c8033
noncomputable def c3067trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcc3cf0f333cc0f3fcc00fc03c30f
noncomputable def c3067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3067trl c3067trr
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067tll_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tll.values = true := by
  decide +kernel
theorem c3067tlr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tlr.values = true := by
  decide +kernel
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3067tll c3067tlr (by decide +kernel) c3067tll_closed c3067tlr_closed
theorem c3067trl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067trl.values = true := by
  decide +kernel
theorem c3067trr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067trr.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3067trl c3067trr (by decide +kernel) c3067trl_closed c3067trr_closed
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 15170292477
noncomputable def c3068tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc3c3300ccc30330000c0f03000cc0c330
noncomputable def c3068tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c30300cfccc0f0f03f3c0f00c
noncomputable def c3068tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c3068tlll c3068tllr
noncomputable def c3068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c7ccf10f3c70cf1c03c40cf1333c7cf0cc3c30cf0cfcc30330cccc30f30c03c3000f1
noncomputable def c3068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c3068tll c3068tlr
noncomputable def c3068trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340ccdc333430cdff3c4c0cdf033730cd
noncomputable def c3068trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cb33cd300cbfccd0f3373ccd3f33433cd
noncomputable def c3068trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3068trll c3068trlr
noncomputable def c3068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff333f0c3ff303fcc0cc303f0ccfc03f2333cbccf2033cb00f2303cbc0f2c33cb03f2
noncomputable def c3068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c3068trl c3068trr
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3068t⟩
theorem c3068tlll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlll.values = true := by
  decide +kernel
theorem c3068tllr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tllr.values = true := by
  decide +kernel
theorem c3068tll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c3068tlll c3068tllr (by decide +kernel) c3068tlll_closed c3068tllr_closed
theorem c3068tlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlr.values = true := by
  decide +kernel
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c3068tll c3068tlr (by decide +kernel) c3068tll_closed c3068tlr_closed
theorem c3068trll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trll.values = true := by
  decide +kernel
theorem c3068trlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trlr.values = true := by
  decide +kernel
theorem c3068trl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3068trll c3068trlr (by decide +kernel) c3068trll_closed c3068trlr_closed
theorem c3068trr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trr.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c3068trl c3068trr (by decide +kernel) c3068trl_closed c3068trr_closed
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 16450292477
noncomputable def c3069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33030c0c030f330fccc3f00c0ccc0c330f0cc00330000c3f030c0cc33330
noncomputable def c3069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c43cf1c33c4f0f1033c4ccf1003c7f30c3c0c7330cf0c30330c3cc3300f1
noncomputable def c3069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c3069tll c3069tlr
noncomputable def c3069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd0f334cccdf33373ccd03334f0cdfc334c0cd3f3c7fcf1f03370ccd
noncomputable def c3069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0c0ffccf2cc0cf303fc33cbc0f2033cb00f2f00c800f2303c8ccf2
noncomputable def c3069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3069trl c3069trr
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3069t⟩
theorem c3069tll_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tll.values = true := by
  decide +kernel
theorem c3069tlr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tlr.values = true := by
  decide +kernel
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c3069tll c3069tlr (by decide +kernel) c3069tll_closed c3069tlr_closed
theorem c3069trl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trl.values = true := by
  decide +kernel
theorem c3069trr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trr.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3069trl c3069trr (by decide +kernel) c3069trl_closed c3069trr_closed
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 17730292477
noncomputable def c3070tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c30c33c30c00c33f3300c033030ccccc3c3300ccc30330000c0033030cc0f330
noncomputable def c3070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd30337c0cd3f3c43cf1cf3c7fcf1333c40cf1c33c400f13cc33f30cc03c7ccf1
noncomputable def c3070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c3070tll c3070tlr
noncomputable def c3070trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2c03c8c0f2fc0c8c0323c0c800f23f3343ccdcf334cccd033370ccdf3337fccd
noncomputable def c3070trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccff333fcc0fff0330c0fff03fff3cbccf23f3cb0cf2fc3c80cf2333cb3033
noncomputable def c3070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3070trl c3070trr
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3070t⟩
theorem c3070tll_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tll.values = true := by
  decide +kernel
theorem c3070tlr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tlr.values = true := by
  decide +kernel
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c3070tll c3070tlr (by decide +kernel) c3070tll_closed c3070tlr_closed
theorem c3070trl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070trl.values = true := by
  decide +kernel
theorem c3070trr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070trr.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3070trl c3070trr (by decide +kernel) c3070trl_closed c3070trr_closed
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 19010292477
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33c0c0c3330c3cc3f3000c0330ccc0c0c
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdc3c4cf1f3c4ccd
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33c3c83f2c0cb33203cb3f2
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 22850292477
noncomputable def c3072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c0cf030f3000c0330ccc3f30
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13c33f0c03c4cf1
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3072tll c3072tlr
noncomputable def c3072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3cb032f3343cdcf37332
noncomputable def c3072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcff330ccf3333ccc3f
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3072t⟩
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tll.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tlr.values = true := by
  decide +kernel
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072trl.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072trr.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
