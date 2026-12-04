import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c2580M : Machine 4 := unpackMachine4 1333399257
noncomputable def c2580tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cc57225740079a44a35115e69125744579a44000001be470000456f91c000000006028d4000018095d000006028d40079a44
noncomputable def c2580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4af98af2851468003ca104ae000f285146e62bca195d0bcc57400000003281a3503cc57425740f315d0a350bcc5740000662b281
noncomputable def c2580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49485256) c2580tll c2580tlr
noncomputable def c2580trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a2801e62d80004565382000e000de58003e62b7966a2998adb96e8a662b6e5002598aeef5a8a00036e5ba28000db940000065382
noncomputable def c2580trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4aebcc50bd1468f3142f04ae3cc50bd146af3142f002515e6379146800040f6a2915e62dae8a45798b6002401e637812b800040f
noncomputable def c2580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3198140520630) c2580trl c2580trr
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415934397) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115e403caf311e6398ac0018000), (unpackWindows 8 3 5 0x4af7451a8a0012451b2ba28d40000), c2580t⟩
theorem c2580tll_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tll.values = true := by
  decide +kernel
theorem c2580tlr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tlr.values = true := by
  decide +kernel
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49485256) c2580tll c2580tlr (by decide +kernel) c2580tll_closed c2580tlr_closed
theorem c2580trl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trl.values = true := by
  decide +kernel
theorem c2580trr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trr.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3198140520630) c2580trl c2580trr (by decide +kernel) c2580trl_closed c2580trr_closed
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415934397) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 3893399257
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4fcc00c03cccf33fcc
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fffc8cfef3fb3f230cbc320fc8ff2
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 10293399257
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cffe0cf8cfe303c3f203f43fd03c403003c03cc0fc403e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 14133399257
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0fc8cfe03c40fd00c3c300f30cfd
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 15413399257
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f233f80f100c03ccf0c40fd
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 16693399257
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f233f80fd00c03cc03c7c32
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 21813399257
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc8cfe03c40300f300fd
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 23093399257
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff80fe33f8ffe0ff43f103f43cc00c03f003c43f2
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 565439257
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff40fdc0f733dc3f4fcc03c4ccc00c00f00f303f1
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fffef3f8ffe330c33efcf8ff233c83f2f0f8cfe
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 1461287297
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033ccfe0fc8c3e000c03103c40cc00c000c0f300f2
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 1525287297
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033fc320fc8cfe03c403200c000c0f30c32
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 1845287297
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033fc320fc8cfe03c403200c000c0f30c32
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 2101287297
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033cffe03f8cfe00cc3f130c40f103300300fc000c0f303f2
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 2165287297
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f233f803303c4c3200c000c0f33c32
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 2229287297
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03330cfc3303c43f200c000c0f30cfe
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 2613295297
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0fc8cfe03c40300f3000d
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 3893287297
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0ff80fe33f8ffe0fc80f10fc43f000c00f00f3003e
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 5301287297
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30f8cfe000c0f103c83cc00c00cc00c43f2
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 5365287297
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3f233f800300c8c3200c03cc03c7c32
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 5941287297
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cccfe3ff800f0fc80f10fc43cc00c03f030c40fe
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 12085287297
noncomputable def c2600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4fccff300f13333ccc00c00f003303cc
noncomputable def c2600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fcbff200fbf3230cbc323ccbcf2
noncomputable def c2600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2600tll c2600tlr
noncomputable def c2600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303000cc03f00cffefcf8cfef3fbffe
noncomputable def c2600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30ffc0c00fc03f30f
noncomputable def c2600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2600trl c2600trr
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600tll_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tll.values = true := by
  decide +kernel
theorem c2600tlr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tlr.values = true := by
  decide +kernel
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2600tll c2600tlr (by decide +kernel) c2600tll_closed c2600tlr_closed
theorem c2600trl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600trl.values = true := by
  decide +kernel
theorem c2600trr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600trr.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2600trl c2600trr (by decide +kernel) c2600trl_closed c2600trr_closed
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 14197287297
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff33fb3f23fcbcfec3c4fcc03c43cc00c0c0ccf303f2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 14325287297
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f1c3c4032cf30fcc00c0c0c0f33fcc
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb00303ffff20fcb3f23fc8cfe
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 14389287297
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303ffcfe3fc8cfe000c3f203c70f1cf3003030303cc3f333f2
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 14645287297
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f233fb00303c4c3200c0c0c0f33c32
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 14965287297
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303ffff20fcb3f23fc8cfe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 15029287297
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ff300f1c3c73cc00c0c0c0f30fcc
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3303ffcfe3fcbff233fb033
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 15413295297
noncomputable def c2607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3d0b8e57400002e395c8a3d038e57425740e395d0000001b6470000656d91c000000006028f4000018095d000006000000e395c8
noncomputable def c2607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ae000e285147800040d04ae000103514780038a195d195c69900000003281a3d001c69925740071a64a3d195c6990000472b281
noncomputable def c2607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2573807621584) c2607tll c2607tlr
noncomputable def c2607trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a2801c72f80006565382000e000da58003c72b696451eb8e50b412bae3942d04af1cae2851478e3942d04ae38e50b40000065382
noncomputable def c2607trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba291cadf1de8a00037c7ba28000df1de8a472b7c7002595c73780090003bb77a2995c72fae8a6571cbe002401c7378009472bbb7
noncomputable def c2607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3198140488894) c2607trl c2607trr
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187498866849) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb8e471ce57100e31cac0018000), (unpackWindows 8 3 5 0x4af7451e8a0012451f2ba28f40000), c2607t⟩
theorem c2607tll_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tll.values = true := by
  decide +kernel
theorem c2607tlr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tlr.values = true := by
  decide +kernel
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2573807621584) c2607tll c2607tlr (by decide +kernel) c2607tll_closed c2607tlr_closed
theorem c2607trl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607trl.values = true := by
  decide +kernel
theorem c2607trr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607trr.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3198140488894) c2607trl c2607trr (by decide +kernel) c2607trl_closed c2607trr_closed
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187498866849) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 18037287297
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f300fccc3f30cfccc0f30c3cc000c3c03000f33c3cc
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f23c3c7f0f100fc800f1cff30ffccfff3300f1
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0033cffbf3fe3c00c33fef0fc830fecc3fb33fe
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff00fff03ff30ffc30ff3c0fc00ffc03ff30ff
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 18101287297
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0c40f1c3c73cc3f33ccc00c0ccc0f33fcc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00f03f30fccfef3fbff2cfc8ff2f0f8c03
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 18165287297
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f1c0c8c323f33fcc00c03cccf300f1
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fccfecfc8ff2ffcbcfe
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 18741287297
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c40f1c3c4fcc00c03cccf33fcc
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ffcfe3fcbff233fbc33
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 19125287297
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3f200c03cc03c4cfe
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 24885287297
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e0cf83f20cc8cf23fc8fcc03c4ccc00c00f00f303f1
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fccc30f0cffe33fbcfefff8fc3
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 53287377
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10cc83cc00c00f03330fcc
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbcfe3ffbf3e3fcbc3e0cf8cfe
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 245287397
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3e33f8ffe03c40f200c00cc0f303f2
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 4149287397
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803230cbc320f300f100c00f00fc03f1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c3003c0cf3ff830303f8cfe0ff80c3
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 10549287397
noncomputable def c2617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fccff30ccc00c00f00333ccc
noncomputable def c2617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c2617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2617tll c2617tlr
noncomputable def c2617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33fbcfe3ffbc3effc803e30fbf3e
noncomputable def c2617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f033c30f030c3c3003cf0f
noncomputable def c2617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2617trl c2617trr
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tll_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tll.values = true := by
  decide +kernel
theorem c2617tlr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tlr.values = true := by
  decide +kernel
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2617tll c2617tlr (by decide +kernel) c2617tll_closed c2617tlr_closed
theorem c2617trl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617trl.values = true := by
  decide +kernel
theorem c2617trr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617trr.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2617trl c2617trr (by decide +kernel) c2617trl_closed c2617trr_closed
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 1845287397
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbff100c83f1ff300f13fc43cc3333ccc0fc003003c30f0cfc0fcc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fffe0ff8ffe0c0ccfef0fbf3e0fc8f32fccbcf2ffcbcfe
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 3125287397
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f3200c83f1cfc4c3203c4fccff33ccc00c0ccc0f330f1
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33fbc3efcf8ff2f3c83f2ffcbcfe
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 4405287397
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f200fc8c3f2030c800f100fc43f3233f30f3cc03f3003cc000c000f030f30ffcc
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f03c0c3f03cfffbf3fe0fffbfffe0cffb30fefc3f80c3e33fc8fff20c3fb33fe
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0x3c3300), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 5685287397
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c8f32f0c8332fcc8032ff300f10f300303333ccc3f30c32
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0f0c0c3c30f3c3fffbcfe3ffbf3effcbc3e33f8303
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 8245287397
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c8f32fcc8c3203c4032f0c8fccf3303ccf0300300030c0c3333fcc
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c303003fc0ffffbcfe3ffbf3effcbc3e33f8003
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 10805287397
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80f10fc4c323f33ccc0f300cc00c00f03333fcc
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cffefff830f33fbc3efcf803e0fcbff230fbcfe
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 12085287397
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f23cc8c32f0cbf3203c4fccff33ccc00c0ccc0f30032
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f000cffefff8cfef0fbf3ef3f8303
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 15925287397
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c803230c8ff1f3c43f1ffc40f13f33fccf3300300fc0ccc0f30cf1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffff83fe3ff830333fbc3efcf83f2fccbcf2ffcbcfe
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 17205287397
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cbc3200c8c323cc8fccff33ccc00c0ccc0f300f1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfff3e33fbff20fc8ff2f0fbcfe
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 18485287397
noncomputable def c2627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c2627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbf32f3cbc320fc403230c8f32
noncomputable def c2627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2627tll c2627tlr
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfc3330fcc3ff0fffef3f8ffefcfbc3e0cf8f3e33f8303
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tll_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tll.values = true := by
  decide +kernel
theorem c2627tlr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tlr.values = true := by
  decide +kernel
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2627tll c2627tlr (by decide +kernel) c2627tll_closed c2627tlr_closed
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 21045287397
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f3200c80f10fc4c323f33ccc0f300cc00c00f03333fcc
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033ffbffe0cfff3e33fbff2f3c83f2f0fbcfe
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 23605287397
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8f32fcc8c320fc4032f0cbfcc0f30fcc33300300fc00ccf3300f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbcfe3ff830303f8f3efcf8c3e0fcbff2f0f8cfe
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 24885287397
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff300f100c83cc00c0cccf330fcc
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf20cc8f32fccbcf2
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2630tll c2630tlr
noncomputable def c2630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030cffefcf8cfef3fbffe
noncomputable def c2630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2630trl c2630trr
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630trl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630trl.values = true := by
  decide +kernel
theorem c2630trr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630trr.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2630trl c2630trr (by decide +kernel) c2630trl_closed c2630trr_closed
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 2165287397
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f300f10fc4ccc00c00f00fc03cc
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffe0ccfcfe3fcbc3e33f8ffe
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 8565287397
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffe0ccfcfefcf8cfe3ff8ff233c83f23f3003033303cc03c7c3e
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 9845287397
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f103c8cf20f30fcc00c00cc3330031
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 11125287397
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fcc8c320fc4032f0cbfcc0f30fcc333003003c00ccf3300f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8333fcf8c3ef0fbff20fc8ff200f8cfe
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16245287397
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cf10fc4ff10f30fcc00c03f033300f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccfcfe3fcbc3e33f83fe
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 21365287397
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f133c83cc00c00f03330fcc
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffffe0ccfcfef0fbf3e33f8ffe
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 22645287397
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffffe0ccfcfefcf8cfe3ff8ff233c83f23f3003033303cc03c7c3e
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 23925287397
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80f233c83f20f30fcc00c00cc33300f1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 2229287397
noncomputable def c2639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc300cc3330f000c303003c03f0
noncomputable def c2639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4ff1ffc4cf13f33fcc03c7cf1
noncomputable def c2639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2639tll c2639tlr
noncomputable def c2639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc330ff8ffefffbc33
noncomputable def c2639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f3fcfff3f03cf0f
noncomputable def c2639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2639trl c2639trr
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639tll_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tll.values = true := by
  decide +kernel
theorem c2639tlr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tlr.values = true := by
  decide +kernel
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2639tll c2639tlr (by decide +kernel) c2639tll_closed c2639tlr_closed
theorem c2639trl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639trl.values = true := by
  decide +kernel
theorem c2639trr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639trr.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2639trl c2639trr (by decide +kernel) c2639trl_closed c2639trr_closed
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 8629287397
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c00f33ccff3f03cffe0fc8cfe0f300303030f0c03c4333
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 11189287397
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03ccfe30f8f3e03c403003303cc0fc8ffe
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 21429287397
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43f10fc83cc00c00f03330fcc
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0ccccf33fcc33f
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 23989287397
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fccfe3ff80f100c03cc0fc8333
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 2613319437
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c73fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec03cc3e3fcbff233fb0f20fcbccdc3c4ccd03cb3f2
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 15413319437
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3c0f030fccc3f333f0000c3f0300cfc0f3f0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33430cdcc33400f130ff3c3fccc0c700f1
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc83fcdc3f34cfcdf3f373fcd
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ffc03ffc0ffcc03ff03f830fecc3fbc03f
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 1333359437
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff03f0cfc00f000c3c30c3c3c3c
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3c3f233f8ccd3fc7ff1f3343fe
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 2613359437
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff3f830f3c3fff2f3343f23fc8cfe
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 3893359437
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3ccfef3fb30fffcb3f23fcb0f2f3340f20fc8c3e
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 10293359437
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13334ffc33f3cfc0ff3ffc
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcf20fcbff2f0c8f32ff3403230cbf32
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfef0fbf3e33f8ffe
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 15413359437
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cfc3f233f8ccd3fc7ff1f3343fe
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 16693359437
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343fc03c4cfc00c3c30f0f3cfc
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3e33cbcf20fc8cfe
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 20533359437
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcffe0fc8cfe0cffccd3f343f1fff00f13337fcd
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 23093359437
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe03f8cfe3ff8c3e03c83f23f343f13337ccdff34f3e
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 2613399437
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e33fbcf2f3f4cf20fc80f10ff303133f0030f0c3c3cf3f0cfd
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 15413399437
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbcfd03c4cfd0fcbffc0ff0ffc33f0030f0c3c3cf3f3c31
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 1333439437
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c73fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3cff2ffc83f233f7cfdcfc8cfe
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 10293439437
noncomputable def c2657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c2657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c2657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2657tll c2657tlr
noncomputable def c2657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc8ff2f0f8332f3f4ffdfff4cf2
noncomputable def c2657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c2657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2657trl c2657trr
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tll_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tll.values = true := by
  decide +kernel
theorem c2657tlr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tlr.values = true := by
  decide +kernel
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2657tll c2657tlr (by decide +kernel) c2657tll_closed c2657tlr_closed
theorem c2657trl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trl.values = true := by
  decide +kernel
theorem c2657trr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trr.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2657trl c2657trr (by decide +kernel) c2657trl_closed c2657trr_closed
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 14133439437
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fbcfd0fc83ff03c7cfc0ff3c3c00c3c3033f0cfd
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 15413439437
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfef3f43f20ffc3fc03c7c3c00c3c3033f0cfd
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 16693439437
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe33f7cfd0fcbcfe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 20533439437
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ff83ff3ffc3f20fc4cfdf3f4cfe
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 23093439437
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33f83fe33f7cfd0fc8ffe
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 1333319457
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfef3f8ff20fcb3f2ffc8ccd03c70f13ff00300ff33fcfff3ccd
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 3893319457
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ffc00c03fccff3ffc
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8cfef3fb3f230cbc320fc8ff2
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 7733319457
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f233f800f03c40cd00c0c300ff0ccd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 9013319457
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4c3100c03f00ff0f31
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cffe0fc80fe33fb00f
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 10293319457
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0c83f233f8ccd00c03fc03c4c32
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 14133319457
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdcff0ffc00c0c300ff3ffc
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33fbcfe00fcff2f3343f2cfcbff2
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 15413319457
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc03ff00fc8c0fe0c3f800f10c33403fc000c033f0cc0c40fcd
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 16693319457
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ffc00c03fccff3ffc
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8ff2f0c83f2cfcbff2
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 20533319457
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0fc8cfe3ff80ff
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 21813319457
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3fe0fc8cfe3ff8ccd0fc4ff103c40300fc03fc33c4fcd
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 10293359457
noncomputable def c2673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c00f003f03fc
noncomputable def c2673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323f37fcd00c8ccdf034f0dfc37ccd
noncomputable def c2673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2673tll c2673tlr
noncomputable def c2673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e00f8c3ef0f83f23ccbf32f3cbff2
noncomputable def c2673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ff3f8ffefff8c0f
noncomputable def c2673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2673trl c2673trr
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tll_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tll.values = true := by
  decide +kernel
theorem c2673tlr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tlr.values = true := by
  decide +kernel
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2673tll c2673tlr (by decide +kernel) c2673tll_closed c2673tlr_closed
theorem c2673trl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673trl.values = true := by
  decide +kernel
theorem c2673trr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673trr.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2673trl c2673trr (by decide +kernel) c2673trl_closed c2673trr_closed
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 3893399457
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ffc00c03fccff3ffc
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8cfef3fb3f230cbc320fc8ff2
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 7733399457
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f43f233fbc3100c0c3c0ff00f1
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 14133399457
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f233f80f100c3c300ff0cfd
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 15413399457
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233fbc3103c4ffc00c03fcfff0cfd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16693399457
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233f8cfd00c03fc03c7c32
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 21813399457
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c40300ff0cfd
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 23093399457
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cfe03c40300ff0cfd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 10293439457
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfdf0f7f3df3f4ffc03c4cfc00c00f00ff03f1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3fffef3f8ffe333c33efcf8ff233c83f2f0f8cfe
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 14133439457
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3c33f0ffc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef3f43f233f8cff
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 1525287497
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f1c3c7032cff0ffc00c303c0ff3ffc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3f8c03333fff20fcb3f23fc8cfe
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 1589287497
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc00cc03333fcfe3fcbff233f8003
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 1717287497
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c003cc0f33fc
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333ccfecfc8ff2ffcbcfe
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 1909287497
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003f00f333fcfe3fcbff233f8c03
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 2101287497
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c73fc00c303c0ff0ffc
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333ccfecfc8ff2ffcbcfe
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 2165287497
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333ccfecfc8ff2ffcbcfe
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 2229287497
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcfe3fcbff233f8c33
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 2549287497
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc03c70f10ff33fc00c003cc0f0ffc
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fcfe3fcbff233f8c33
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 2613295497
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcfe333fff2cfc8ff233fb00d03c70f13ff00300ff33fcfff03f2
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 2613335497
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe333f30d03343f20ff00f100c0c300cc300d
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 3893295497
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34fcdc3c7ffc03c43cdcff30fc0ff3cf000c0cf003f0ffc
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcfec0f8cfe303f3f23fcbc32c0c8c320fcbff2
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 3893335497
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333ccfeccfb0fecff83f203c43cd3fc00300cc0cf00ff303e
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 3893375497
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3c7ffc03c43fdcff3cfc0ff3cf000c0cf033f0ffc
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcfec0f8cfef03f3f23fcbc32c0c8c320fcbff2
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 5237287497
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c4ffc00c03fccff3ffc
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcfe3fcbff233f8003
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 5301287497
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200c40f1c3c73fc3ff30fc00c00fc0ff3ffc
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303ccfef3fbff2cfc8ff230f8003
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 5365287497
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f100c8c323ff3ffc00c03fccff00f1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333ccfecfc8ff2ffcbcfe
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 5557287497
noncomputable def c2699tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5520005b2a1548676dca804e99db72a153a676dca80000d1be67013a0008ca800000000600000676d180000001be67153a0008ca8
noncomputable def c2699tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28aa6db9dc10000000ca040006da328182a9b6e77069055b2f9f454e8005b2a2905372f9f49d14dcbe7d27455b2f9f4
noncomputable def c2699tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84288826536) c2699tlll c2699tllr
noncomputable def c2699tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a982d9dd182a7b6e77468a9edb9dd100260b677468a98119dd1a2a80b677040098119dd182a60467744009edb9dd1
noncomputable def c2699tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2905373b6cea4148cedb3a745233b6ce0000dcedb38003eda379600000194e080003465382000e000de58000233b6ce
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794281868753) c2699tlrl c2699tlrr
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244660272577) c2699tll c2699tlr
noncomputable def c2699trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82ba0b65fba7455b3bed282bbb6e5fba8aeedb97eea414dcefb4a745373bed200016cedb3a9055b3b6ce9d156cedb3a9055b3bed2
noncomputable def c2699trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29055b3ba379d148cee8de905373ba379d14dcee8de9050000b239d14000100c13a000050f04e99db543e905233ba37
noncomputable def c2699trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2795624044526) c2699trll c2699trlr
noncomputable def c2699trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15480008567a2a60b668fe9050000b5b9d140002d6e8a9edb9a3f0026000e8fc009eda3a3f82a7b6e68fe0a982d9a3f
noncomputable def c2699trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28aa02d986f82a9b6e61be8aa6db986f82a80b661be0aa011986f54e99db559d548001656754e8005959e8aa011986f
noncomputable def c2699trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462544815463) c2699trrl c2699trrr
noncomputable def c2699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2698677303863) c2699trl c2699trr
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2698639554254) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb676dced19d82d9db72046400b676d0011b68c0018000), (unpackWindows 11 3 5 0xa9d013a515482a9454e0a9801355213a2a9050000), c2699t⟩
theorem c2699tlll_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tlll.values = true := by
  decide +kernel
theorem c2699tllr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tllr.values = true := by
  decide +kernel
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84288826536) c2699tlll c2699tllr (by decide +kernel) c2699tlll_closed c2699tllr_closed
theorem c2699tlrl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tlrl.values = true := by
  decide +kernel
theorem c2699tlrr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tlrr.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794281868753) c2699tlrl c2699tlrr (by decide +kernel) c2699tlrl_closed c2699tlrr_closed
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244660272577) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699trll_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trll.values = true := by
  decide +kernel
theorem c2699trlr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trlr.values = true := by
  decide +kernel
theorem c2699trl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2795624044526) c2699trll c2699trlr (by decide +kernel) c2699trll_closed c2699trlr_closed
theorem c2699trrl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trrl.values = true := by
  decide +kernel
theorem c2699trrr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trrr.values = true := by
  decide +kernel
theorem c2699trr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462544815463) c2699trrl c2699trrr (by decide +kernel) c2699trrl_closed c2699trrr_closed
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2698677303863) c2699trl c2699trr (by decide +kernel) c2699trl_closed c2699trr_closed
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2698639554254) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 5621287497
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003cf00fc000cf03e0c3fbc0030c3c8f031003c403fc000c030fc300c403f2
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 5941287497
noncomputable def c2701tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x38900014066a99a61bc87066986f0a2400050145615354a1e7054d9380000000c0000236c3000000cd447247054d938
noncomputable def c2701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c38015326007003345801db0cd1658a0054c9b091366d710006c31404045356359a9e4d9b5c4000314702
noncomputable def c2701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c2701tll c2701tlr
noncomputable def c2701trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x91c000385d158000a0f4568db283de70000e17c2f4d9a6d96280009039aa66dbdea1c19b6f92aaf4d9a6d9c38000903
noncomputable def c2701trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x30853670a758a56399bca99356a8faa14d9c29e6a854de570116c358dea78015c4fc24005713e1c054e467
noncomputable def c2701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1140905527) c2701trl c2701trr
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22600518) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0x5638db4d94d51530056c3003000), (unpackWindows 14 2 6 0x8709aa2a6c24c21aa1a9e91c79c45601170e58a000), c2701t⟩
theorem c2701tll_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tll.values = true := by
  decide +kernel
theorem c2701tlr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tlr.values = true := by
  decide +kernel
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c2701tll c2701tlr (by decide +kernel) c2701tll_closed c2701tlr_closed
theorem c2701trl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trl.values = true := by
  decide +kernel
theorem c2701trr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701trr.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1140905527) c2701trl c2701trr (by decide +kernel) c2701trl_closed c2701trr_closed
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22600518) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
