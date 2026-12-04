import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3575M : Machine 4 := unpackMachine4 837499537
noncomputable def c3575tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x744000370a400007967961d0000096de5874000059e584010006000cf3dc000000000c40100001b7961004744a0000c93c5535400cd6ca1354a0000cd340074400c96ca00000000003001d12800000c01354a0000cd244535400cd6ca001e00000cf70
noncomputable def c3575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xcf3dc611d14c335b795535530cd6de551d14db7967954745359e59e554d54d6796795535536de59e5545354d6de593554d57967964d00744d6de593401d17967964d0001db796791400070c96de4545355e59e593554d535b7964d
noncomputable def c3575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31572991557) c3575tll c3575tlr
noncomputable def c3575trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x55354d6de4d6801d135b7935a45354d6de4d6914d525b7935a55355e59e4d6801d125b7935a5535496de4d6801d17967935a0074400cf28f8000700372046007440000283800000031070200001e5841c0800003cf707020000033dc607914d57967935a
noncomputable def c3575trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x135530cd6d57b4d54c325b55ec74530cd6d57b4d54db79655ed355359e5957b1d14db79655ec74530c96d57b0001c33cf45cc000759e591130001db796444d54d500334a6e5535400c929b914d500334a6e0001c0003444c745359e5957b
noncomputable def c3575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 304380040596078) c3575trl c3575trr
noncomputable def c3575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068169857) c3575tl c3575tr
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xd6de25b79e59e0cd6c325b6de5967960cf3c00cf0033400c90000c0000), (unpackWindows 7 3 6 0x154d54535535531d14c01d10001c0000), c3575t⟩
theorem c3575tll_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575tll.values = true := by
  decide +kernel
theorem c3575tlr_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575tlr.values = true := by
  decide +kernel
theorem c3575tl_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31572991557) c3575tll c3575tlr (by decide +kernel) c3575tll_closed c3575tlr_closed
theorem c3575trl_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575trl.values = true := by
  decide +kernel
theorem c3575trr_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575trr.values = true := by
  decide +kernel
theorem c3575tr_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 304380040596078) c3575trl c3575trr (by decide +kernel) c3575trl_closed c3575trr_closed
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 2) c3575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068169857) c3575tl c3575tr (by decide +kernel) c3575tl_closed c3575tr_closed
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 837507537
noncomputable def c3576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc1cff00c1c0f0ff0ffc30fc0fc0cf0f3c00f000c3030c3c33f0
noncomputable def c3576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ff38cf3fc3830e3c3bcce0cc8fcdff37fc10f04fc10f37c0e
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3576t⟩
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tl.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tr.values = true := by
  decide +kernel
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 837531537
noncomputable def c3577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c303003c0cf0
noncomputable def c3577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33fc3ff3cfcc0f30fc33f03fc
noncomputable def c3577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3577tll c3577tlr
noncomputable def c3577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4fc13307cc10f07fc1
noncomputable def c3577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0ef03830e3c3bcce
noncomputable def c3577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3577trl c3577trr
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3577t⟩
theorem c3577tll_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tll.values = true := by
  decide +kernel
theorem c3577tlr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tlr.values = true := by
  decide +kernel
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3577tll c3577tlr (by decide +kernel) c3577tll_closed c3577tlr_closed
theorem c3577trl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577trl.values = true := by
  decide +kernel
theorem c3577trr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577trr.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3577trl c3577trr (by decide +kernel) c3577trl_closed c3577trr_closed
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 837539537
noncomputable def c3578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c303003c0cf0
noncomputable def c3578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f307c01c0f30fccff00c1
noncomputable def c3578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3578tll c3578tlr
noncomputable def c3578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff7cfdff07c3d33f43fd
noncomputable def c3578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0ef03830e3c3bcce
noncomputable def c3578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3578trl c3578trr
noncomputable def c3578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3578tl c3578tr
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3578t⟩
theorem c3578tll_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tll.values = true := by
  decide +kernel
theorem c3578tlr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tlr.values = true := by
  decide +kernel
theorem c3578tl_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3578tll c3578tlr (by decide +kernel) c3578tll_closed c3578tlr_closed
theorem c3578trl_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578trl.values = true := by
  decide +kernel
theorem c3578trr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578trr.values = true := by
  decide +kernel
theorem c3578tr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3578trl c3578trr (by decide +kernel) c3578trl_closed c3578trr_closed
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3578tl c3578tr (by decide +kernel) c3578tl_closed c3578tr_closed
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 837547537
noncomputable def c3579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3040c133070fcffc303ccff33f0f3c03f0c3c0030c0c00f033c0ff0
noncomputable def c3579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cfccefc38cce3f3830e0ccbc0e3ff4fc1ff043fdfff4f0e
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3579t⟩
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tl.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tr.values = true := by
  decide +kernel
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 837571537
noncomputable def c3580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c303003c0cf0
noncomputable def c3580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff03fcffc303cc3f33fc
noncomputable def c3580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c3580tll c3580tlr
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0c38f0ef3383323ff7ffdff07cc10f04fc10ff7c0e
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3580t⟩
theorem c3580tll_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tll.values = true := by
  decide +kernel
theorem c3580tlr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tlr.values = true := by
  decide +kernel
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c3580tll c3580tlr (by decide +kernel) c3580tll_closed c3580tlr_closed
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 837579537
noncomputable def c3581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc1cff00c1c0f0ff0ffc30fc0fc0cf0f3c00f000c3030c3c33f0
noncomputable def c3581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ff38cf3fc3830e3c3bcce0cc8ffdfff7fc10f04fc10ff7c0e
noncomputable def c3581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c3581tl c3581tr
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3581t⟩
theorem c3581tl_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tl.values = true := by
  decide +kernel
theorem c3581tr_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tr.values = true := by
  decide +kernel
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c3581tl c3581tr (by decide +kernel) c3581tl_closed c3581tr_closed
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 837587537
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c307cffc00307c3fcf03f003fc03ff0fff03cfc00ff03c3c00030f00c0c0f000fc3c03c
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30c3cc33f303f38f0ce3cf38ffce0cc380f323c0383ffd03f0433fd00cc80f0e
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 2) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 837443557
noncomputable def c3583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1c3f33fc03043f0cfc00f000c3030c3c303c
noncomputable def c3583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcff0ef33bfcef03830e3f07fc10cc8f0e
noncomputable def c3583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3583tl c3583tr
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583tl_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tl.values = true := by
  decide +kernel
theorem c3583tr_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tr.values = true := by
  decide +kernel
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3583tl c3583tr (by decide +kernel) c3583tl_closed c3583tr_closed
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 837443597
noncomputable def c3584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10f040c1c3f33fc33043f0cfc00f000c3030c3c303c
noncomputable def c3584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff38cf3f3ccf0efc3bc0eff043320c3bcce
noncomputable def c3584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3584tl c3584tr
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3584t⟩
theorem c3584tl_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tl.values = true := by
  decide +kernel
theorem c3584tr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tr.values = true := by
  decide +kernel
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3584tl c3584tr (by decide +kernel) c3584tl_closed c3584tr_closed
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 840643217
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0ef0ccc3200c30010307c32
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 843843217
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cff32f03bc33cccbc320ccb0c100c00c1c0c8f32
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 847043217
noncomputable def c3587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c0cff32f03bc33cccbc320ccb0c100c00c130c8f32
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3587t⟩
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  decide +kernel
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 853443237
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e33cc332f03830e30300c100c3030ccc0cc1
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 853443257
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc0ec0040c100c0c0cf030c32
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 853443277
noncomputable def c3590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc0e3ccbf3230cc332c0cbc3203040303033c0cc307332
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3590t⟩
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  decide +kernel
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 853443297
noncomputable def c3591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc0e3ccbf32c0cc33230cbc3203040303033c0cc307332
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3591t⟩
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  decide +kernel
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 853443337
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e303003000300c1
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 853451357
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e0304030303000d
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 853459357
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003400100c0c0cf033001
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cc33200c8c32f0cbc0e
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 853467357
noncomputable def c3595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d03070c100c0c0cf03000d
noncomputable def c3595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf33ccbf32f0c8332cccbc0e
noncomputable def c3595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3595tl c3595tr
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3595t⟩
theorem c3595tl_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tl.values = true := by
  decide +kernel
theorem c3595tr_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tr.values = true := by
  decide +kernel
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3595tl c3595tr (by decide +kernel) c3595tl_closed c3595tr_closed
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 853475357
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d3037c0d03070c100c0c0cf03000d
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3fccbc0e0ccb3323cc8033
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 853491357
noncomputable def c3597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e0304030303000d
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3597t⟩
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  decide +kernel
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 853499357
noncomputable def c3598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc330cc8032f0cbc0e30340c10037c0c00c0c0c0007c0d
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3598t⟩
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  decide +kernel
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 853507357
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 853515357
noncomputable def c3600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc30f33c03800333c0cc3032fc0c800c1000c0300c000340332
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3600t⟩
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 2) c3600t.values = true := by
  decide +kernel
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 853531357
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303f4332f0380c100c0c30303003d
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 853539357
noncomputable def c3602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc800ef0380c100c0c0c300403d
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3602t⟩
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  decide +kernel
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 853547357
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f03803d30f7c0c00c0c0c0307c3d
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 853555357
noncomputable def c3604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0ef0c833230cc03d30f7c0c00c0c0c0307c3d
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  decide +kernel
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 853571357
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f33bc0efc3bfce00f40c10f04c0c00c00f03c30332
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 853579357
noncomputable def c3606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e0304030303003d
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3606t⟩
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  decide +kernel
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 853595357
noncomputable def c3607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cff033003ccf00e00cc8300e0c0ccf032000f4003200004003000030300c00307f032
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3607t⟩
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607t.values = true := by
  decide +kernel
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 853443377
noncomputable def c3608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3003bc0e03040303030332
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3608t⟩
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  decide +kernel
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 2133443397
noncomputable def c3609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff038cf303040303030332
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3609t⟩
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  decide +kernel
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 3413443397
noncomputable def c3610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c100c800100c0c0cf033001
noncomputable def c3610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc330ccbc0e30cccf3
noncomputable def c3610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3610tl c3610tr
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3610t⟩
theorem c3610tl_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tl.values = true := by
  decide +kernel
theorem c3610tr_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tr.values = true := by
  decide +kernel
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3610tl c3610tr (by decide +kernel) c3610tl_closed c3610tr_closed
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 4693443397
noncomputable def c3611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb032f0c833203070c100c0c0cf030032
noncomputable def c3611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0cccf3fccbc0e30cfcf3
noncomputable def c3611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3611tl c3611tr
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3611t⟩
theorem c3611tl_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tl.values = true := by
  decide +kernel
theorem c3611tr_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tr.values = true := by
  decide +kernel
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3611tl c3611tr (by decide +kernel) c3611tl_closed c3611tr_closed
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 8533443397
noncomputable def c3612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff038cf303040303030332
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3612t⟩
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  decide +kernel
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 9813443397
noncomputable def c3613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30003c303300cc8f00efc0cc00323c0c80001000c0300c00307f032
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3613t⟩
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 2) c3613t.values = true := by
  decide +kernel
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 11093443397
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c8c32f0cbc0c00c000c30300c1
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303cc33303bc0e00cfc33
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 16213443397
noncomputable def c3615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003bc0e33cc0c100c0c0c3004332
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3615t⟩
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  decide +kernel
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 21333443397
noncomputable def c3616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03fff3bf0ef338cf30cc80c10f04c0c00c00f03c33c0e
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3616t⟩
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  decide +kernel
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 22613443397
noncomputable def c3617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff038cf303040303030332
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3617t⟩
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  decide +kernel
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 23893443397
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf3fc380ce00fc33203c8c0c00c03300307c0e
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 853451437
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c3c03070c100f303c00c0c30f0c0c3c
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccbc0e33cf3323337ccd0cc8f32
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 853459437
noncomputable def c3620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0c1c034ccdf0f000100c3c3030f00c1
noncomputable def c3620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf33ccbf32f0c8332cccbc0e
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3620t⟩
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tl.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tr.values = true := by
  decide +kernel
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 853467437
noncomputable def c3621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038cf30cc800ec0380c10337c3000c0c3030f0ccd
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3621t⟩
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  decide +kernel
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 853491437
noncomputable def c3622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c3622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcceff38cf30ccbc0e33343cd3f37f0e
noncomputable def c3622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3622tl c3622tr
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3622t⟩
theorem c3622tl_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tl.values = true := by
  decide +kernel
theorem c3622tr_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tr.values = true := by
  decide +kernel
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3622tl c3622tr (by decide +kernel) c3622tl_closed c3622tr_closed
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 853499437
noncomputable def c3623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a5891d000189624740004b122010000000c804000555220100000aaa4740038008bb43b5e0022f11afb8000aa00000000060007b8000aa08bee0002a81f178008bc4
noncomputable def c3623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f17d552c453b5f2c4b1162f8e25893d01db89624f5af8e25893d3b5f554b114076aa5893d6be2a9624f5af882aa93d000f2c4b0d407682aa93d8be20aaa4f62f8aa5893d
noncomputable def c3623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028992053) c3623tll c3623tlr
noncomputable def c3623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af8aa587ca8be2a961f2a2f882aa7ca01da0aa9f29af882aa7ca01daa961f280002a4438200018910e09f17801555d000e0055574ed7801555d00000190e08076800040e
noncomputable def c3623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed7cb128e37c5f2c4a38ced7d5528e33b5e00562adf1780158ab7c5f554a38c0038003693000f5549a4daf880004566be38961f2a2f8e2587ca8be20001158003cb12693
noncomputable def c3623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31912724426) c3623trl c3623trr
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136690732101) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc4b0a96000acb12aaa40aa80018000), (unpackWindows 7 3 5 0x117c5af8be2f3b5e03b40038000), c3623t⟩
theorem c3623tll_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tll.values = true := by
  decide +kernel
theorem c3623tlr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tlr.values = true := by
  decide +kernel
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028992053) c3623tll c3623tlr (by decide +kernel) c3623tll_closed c3623tlr_closed
theorem c3623trl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trl.values = true := by
  decide +kernel
theorem c3623trr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623trr.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31912724426) c3623trl c3623trr (by decide +kernel) c3623trl_closed c3623trr_closed
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136690732101) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 853507437
noncomputable def c3624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e33cc332f03830e30f00c100c3c30fcc0ccd
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3624t⟩
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 1) c3624t.values = true := by
  decide +kernel
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 853531437
noncomputable def c3625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfcfd0ccbc0ef0f00c100c3c3030f0cfd
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3625t⟩
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 1) c3625t.values = true := by
  decide +kernel
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 853539437
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3cf00403c00c0c30f0c0c3c
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc0ef03bcfdf0f40fd33f4332
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 1) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 853547437
noncomputable def c3627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332f0380c100c3c3030f0cfd
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3627t⟩
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 1) c3627t.values = true := by
  decide +kernel
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 853571437
noncomputable def c3628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccbc0e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3628t⟩
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 1) c3628t.values = true := by
  decide +kernel
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 853579437
noncomputable def c3629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f3c0307ff000c3c30f3c0c3c
noncomputable def c3629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cfc0e0ff4ffd0ccbcce
noncomputable def c3629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3629tl c3629tr
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3629t⟩
theorem c3629tl_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tl.values = true := by
  decide +kernel
theorem c3629tr_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629tr.values = true := by
  decide +kernel
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 1) c3629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3629tl c3629tr (by decide +kernel) c3629tl_closed c3629tr_closed
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 853587437
noncomputable def c3630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f3bfce33cff0e3ff4332f03bcce
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3630t⟩
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tl.values = true := by
  decide +kernel
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 1) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 853443457
noncomputable def c3631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cc3320038c0e3007c0100c003c30f00c1
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3631t⟩
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 1) c3631t.values = true := by
  decide +kernel
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 853443477
noncomputable def c3632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0ef0cc0c100c0c3cf0f3c32
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3632t⟩
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 1) c3632t.values = true := by
  decide +kernel
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 853443497
noncomputable def c3633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0ef0cc0c100c0c3cf0f3c32
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3633t⟩
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 1) c3633t.values = true := by
  decide +kernel
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 853443537
noncomputable def c3634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f33bc0efc3bfce0f040fc0304c3c00c03f03cf0332
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3634t⟩
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 1) c3634t.values = true := by
  decide +kernel
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 853451557
noncomputable def c3635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332f0380c100c003c30f00cd
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3635t⟩
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 1) c3635t.values = true := by
  decide +kernel
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 853459557
noncomputable def c3636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340c1c307c3c00c0c3c000400d
noncomputable def c3636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc33ccc8f32c0cbc320ccbf32
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3636t⟩
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tl.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636tr.values = true := by
  decide +kernel
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 1) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 853467557
noncomputable def c3637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00ef0380cd00c0c3c0304332
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3637t⟩
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 1) c3637t.values = true := by
  decide +kernel
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 853491557
noncomputable def c3638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccbc0efc380c100c033030f00cd
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3638t⟩
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 1) c3638t.values = true := by
  decide +kernel
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 853507557
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e030403030f00cd
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 1) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 853531557
noncomputable def c3640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e030403030f00fd
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3640t⟩
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 1) c3640t.values = true := by
  decide +kernel
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 853539557
noncomputable def c3641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cc0fd0cc8c0ef0040c100c003c30f0c3d
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3641t⟩
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 1) c3641t.values = true := by
  decide +kernel
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 853547557
noncomputable def c3642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc8c0ef0380c100c003c30f00fd
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3642t⟩
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 1) c3642t.values = true := by
  decide +kernel
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 853571557
noncomputable def c3643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f33bc0efc3bfce03f40c10f04c3c00c03f03cf0332
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3643t⟩
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  decide +kernel
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 853579557
noncomputable def c3644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfccef03bf0eff383c103f4f3c00c0c3c0304332
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3644t⟩
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  decide +kernel
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 853595557
noncomputable def c3645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcfc0efc38cce03040fd00c0c3c0cf0332
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3645t⟩
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  decide +kernel
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 853443577
noncomputable def c3646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f03bf0e03380c100c033030f0332
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3646t⟩
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  decide +kernel
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 2133443597
noncomputable def c3647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0e03cccf3030433200c003c30f0c0e
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3647t⟩
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  decide +kernel
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 4693443597
noncomputable def c3648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0e33cc33200c0c3c030400e
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3648t⟩
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  decide +kernel
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 8533443597
noncomputable def c3649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03bf0e33cc0c100c033030f0332
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3649t⟩
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  decide +kernel
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 11093443597
noncomputable def c3650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff038cf3030403030f0332
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3650t⟩
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  decide +kernel
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 14933443597
noncomputable def c3651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff038cf3030403030f0332
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3651t⟩
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  decide +kernel
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 21333443597
noncomputable def c3652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ffff3bf0ef338cf30cc80c10f04c3c00c03f03cf3c0e
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3652t⟩
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652t.values = true := by
  decide +kernel
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 22613443597
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fffcefc3bcce33cc3c10cc8f3c00c0c3c0307c0e
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 23893443597
noncomputable def c3654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0383320fc8f3c00c033030f00c1
noncomputable def c3654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fccf3f3383ceff38ff3
noncomputable def c3654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3654tl c3654tr
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3654t⟩
theorem c3654tl_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tl.values = true := by
  decide +kernel
theorem c3654tr_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654tr.values = true := by
  decide +kernel
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3654tl c3654tr (by decide +kernel) c3654tl_closed c3654tr_closed
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 856651217
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf164594400380116513ae60045944eb9c588a2d000e00228b4eb98008a2d000f163a8b4000000320101e808b22e007a322c8b85ce808b2280000000018001e8000228173a00008a05ce8c8b2280000458e201
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ae716456cc003c58e5933ae600456cc075b22c74e5cd6c8b1118075822c74e000e000d64d735800044601d608b26e8075b22c9ba000008b1c7800000643820000c710e08075800040e0000c8b1c79735822c446
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011940398673) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11644008c58e645808b00018000), (unpackWindows 4 3 5 0x3ae603ac0038000), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 2) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011940398673) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 856659217
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc0e3037c0d00c30010304c32
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 856667217
noncomputable def c3657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc0e3ccbf3230cc332c0cbc32303403003070c1f037332
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3657t⟩
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 1) c3657t.values = true := by
  decide +kernel
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 856675217
noncomputable def c3658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc0e3ccbf32c0cc33230cbc32303403003070c1f037332
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3658t⟩
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 1) c3658t.values = true := by
  decide +kernel
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 856691237
noncomputable def c3659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e03040300030c0d
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3659t⟩
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 1) c3659t.values = true := by
  decide +kernel
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 856691257
noncomputable def c3660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30370010307c0c00c000c3030001
noncomputable def c3660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cc33200c8c32f0cbc0e
noncomputable def c3660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3660tl c3660tr
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3660t⟩
theorem c3660tl_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tl.values = true := by
  decide +kernel
theorem c3660tr_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660tr.values = true := by
  decide +kernel
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 1) c3660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3660tl c3660tr (by decide +kernel) c3660tl_closed c3660tr_closed
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 856691277
noncomputable def c3661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c3661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf33ccbf32f0c8332cccbc0e
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3661t⟩
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tl.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661tr.values = true := by
  decide +kernel
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 1) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 856691297
noncomputable def c3662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c3662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3fccbc0e0ccb3323cc8033
noncomputable def c3662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3662tl c3662tr
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3662t⟩
theorem c3662tl_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tl.values = true := by
  decide +kernel
theorem c3662tr_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662tr.values = true := by
  decide +kernel
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 1) c3662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3662tl c3662tr (by decide +kernel) c3662tl_closed c3662tr_closed
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 856691337
noncomputable def c3663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e03040300030c0d
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3663t⟩
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 1) c3663t.values = true := by
  decide +kernel
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 856691357
noncomputable def c3664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc33200cbc32f038c0d030400df0300300030c0c0007c0d
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3664t⟩
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 1) c3664t.values = true := by
  decide +kernel
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 856691377
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 1) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 856691397
noncomputable def c3666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc30f33c03800333c0cc3032fc0c800c1000c0000c0c0340332
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3666t⟩
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666t.values = true := by
  decide +kernel
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 856691437
noncomputable def c3667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc38cf30334332f03803c030433000c0c303cc0c0d
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3667t⟩
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 1) c3667t.values = true := by
  decide +kernel
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 856691457
noncomputable def c3668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c01030400df0f000100c003c30f0c01
noncomputable def c3668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f038c33f0cc00e00cbc320cc8c0e
noncomputable def c3668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3668tl c3668tr
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3668t⟩
theorem c3668tl_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tl.values = true := by
  decide +kernel
theorem c3668tr_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tr.values = true := by
  decide +kernel
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3668tl c3668tr (by decide +kernel) c3668tl_closed c3668tr_closed
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 856691477
noncomputable def c3669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0380c13034c3c00c003cf0f3c0d
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3669t⟩
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  decide +kernel
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 856691497
noncomputable def c3670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0ef0c833230cc0c13034c3c00c003cf0f3c0d
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3670t⟩
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  decide +kernel
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 856691537
noncomputable def c3671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f33bc0efc3bfce3c343c1303403c00c00f00304332
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3671t⟩
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  decide +kernel
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 856691557
noncomputable def c3672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc0e030403000f0c0d
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3672t⟩
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 1) c3672t.values = true := by
  decide +kernel
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 856691597
noncomputable def c3673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc0ef0380f30034c0d00c003c0304332
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3673t⟩
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  decide +kernel
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 856699217
noncomputable def c3674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0ef0c833230ccc0df0340c100c00010034032
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3674t⟩
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 1) c3674t.values = true := by
  decide +kernel
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 856707217
noncomputable def c3675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc333038332003bc0e00c8c0df0340c100c00010037c32
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3675t⟩
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  decide +kernel
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 2136715217
noncomputable def c3676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff038cf330340300304332
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3676t⟩
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  decide +kernel
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 8536715217
noncomputable def c3677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff038cf330340300304332
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3677t⟩
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  decide +kernel
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 21336715217
noncomputable def c3678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03fff3bf0ef338cf30cc8c0d3c340c100c00f00f07c0e
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3678t⟩
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  decide +kernel
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
