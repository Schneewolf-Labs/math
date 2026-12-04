import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c584M : Machine 4 := unpackMachine4 8386312477
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55e2da49aa15788e926a8001cda49aa1578800050c000000006014748000180000800014300020e926a8
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14935ce48a38003a258a8e000e894000000320155e23a494d0007369253455e2da494d0000524d711
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894327604) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x228e000120c0e549b4bcabc5526d2f280e50074bca8aaf49369140450000382bc540000e0af150074bca
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbc5526d257e2abd24d8d3039526d257e2ab80038d3011401d247ef15007491f72ae000e34dcabd24d8d3
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351407235) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970268330565) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d003a36921d2549340018000), (unpackWindows 11 3 5 0x1155dcabaaf1001d78a80e5008a8a8e451c0020000), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894327604) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351407235) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970268330565) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 9666312477
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc100030030c0300430f00cfc0f030000c0303000cc03ff0
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c030f0c0cc033303ccc0032003c803cd0033430cd03f340033
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 10946312477
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000c00304f3f0000c0f0303c3c0fff0
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f3300c3c30330ff340032030c83333
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 16066312477
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f333403230cc0c1c30400c00c3c30c030cc1
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 17346312477
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc33f3c8c33f0ffc32f3340320304030f0c000c3334cf2
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 18626312477
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c0c00c3c3000300c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcf3c0c8c3333cc33f
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 22466312477
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030c003040cc10cfc03ff0000c0f0300c3c0000c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00ccc0f330c0fc00f200f340fcd000c83033
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 757544477
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f040cc33303cc33c03f000c3c3003c000c
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfe0ff8ffec0fbc3e0ff403200f80fe
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 709568477
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f403203383cc00c3c3000300c1
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 712768477
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300380ce33f43c100f403200040cc0f300f000c3c3000300c1
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 715968477
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f300c100c3c300030cfd
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 728768477
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300380ce33f40c10f0403200040cc0f300f000c3c300030301
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 731968477
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4fccff300c1f0303cc00c3c3000333cc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c33ccc8f3200cb0320ccbf32
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 735168477
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30400c03303cc33c03f000c0c30f0c0ff0
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3ce00ccc3300c800e03f4cfd0ff40ce
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 741568477
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe30cc032c304cfdc0c83cccf3000c00c3c3030300c1
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 744768477
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c00c3030f0c300c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c803e03f8c3d03070c13304cfd
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 747968477
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13f33fcc03043cc00c3c3000333cc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3ef3f4032f0c80fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 757568477
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303f83fe00c83c133f403e0f3000c03300f000c3c300fc00c1
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 760768477
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3333f403200f83cc030400c00c3c3003303c1
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 767168477
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c133f7fcccf30fcc0304cccf33000c00c3c30f0303cc
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcf0fe30cf03e00cb03203f8cf3
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 709576477
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce0f043cc030400c00c3c300330cfd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 712776477
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103040cc00c3c3000303cc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203f4cfd0ff400e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 715976477
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce0f043cc030400c00c3c300330cfd
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 728776477
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103303cc00043f000c3c3003c000c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f380320f04cfd0ff400e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 731976477
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33ccc0f333ccf0300cc00c3c3000330cc
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd3f07fc1c3043c1cf04cfd
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038f32fcc800ef0c833200cb03230cb332
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 735176477
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040cc0f300c133c0ff000c0c30f0c000c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3803330cc00e33f43fd00c80ce
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 741576477
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13f303cccf300c1c330c0c0333c3000c0c300030ccc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83fec0cb3fd00c8cfd03f70fd0ff403e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 744776477
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33043c103073cc30070c1c33300c0333c3000c303000303cc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e3ff403203f8cfd0ff40fd3f04c3dc3f73fd
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 747976477
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00c83fd33f7cfd3ff43cc030400c00c3c3003303c1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef0c803ef0fbcfe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 757576477
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fe0ff803233f43fd00f80c103303cc0fc0030f0c00f000303c1
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 760776477
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f83fd00c80fe0f043cc030400c00c3c300330cfd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 767176477
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333ccc3033c0c00c3c3000300cc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4fc1ff04cfdc3043c13f33fcc03073c1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fe00cb032cff4ffdfff403e
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 709584477
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200383ce03300c100c3c300030cfd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 715984477
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce0304cfd00c3c300030032
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 728784477
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40cc0f303f000c3c3003c000c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203043c133f400e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 731984477
noncomputable def c619tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcee9cbd0cbf34beef432fceefbbd0cbf3cbeef40002000050c000000006014748000180cbf200006032fc807bbd0
noncomputable def c619tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cdf7796ccbf3ca5e5b007c8f7796ccbf23dde5b32fcee9796c23f2000e5b32fc800396c01f3ba5e5b007cf29796c
noncomputable def c619tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873969104) c619tllll c619tlllr
noncomputable def c619tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cd394bf001f37dd2fc32fcdf74bf004737dd2fc32fc8f74bf001f34e5e5b32fcd39796c01f23dd2fc011c8f74bf0
noncomputable def c619tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e5fba5f794003ee97de53e5fba5f794f978003de504734e52fc00000003201228e000f695f978003de5
noncomputable def c619tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503841430512) c619tllrl c619tllrr
noncomputable def c619tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503853893996) c619tlll c619tllr
noncomputable def c619tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97d397de57e5e3ddf794f97df77de57e5f7ddf794008f297de5000fca5f794f97f297de57e5fca5f794f978f77de5
noncomputable def c619tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x729ca1e011401ee87800052fba1e0001ba72879f99000060e01140000e080005f7438200014e50e080005394892
noncomputable def c619tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171059404261) c619tlrll c619tlrlr
noncomputable def c619tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fceefba3ecbf34bee8f807ceefba3e23f3bbee8f807cd2fba3e01f201ee8f88fc807ba3ecbf201ee8f88fcd2fba3e
noncomputable def c619tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f3ca728fb2fcee9ca3e0009ca728f807cee9ca3e23f3cbee8fb2fcf2fba3e0009ba728f88fcee9ca3e
noncomputable def c619tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33540782654) c619tlrrl c619tlrrr
noncomputable def c619tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553076650) c619tlrl c619tlrr
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2397666789) c619tll c619tlr
noncomputable def c619trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8fcf28c7ca23f3ba31f2b2fcee8c7ca01f3ca31f2b2fc800c7cacbf3ca728f800052fba4623f20031f2807cee8c7ca
noncomputable def c619trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcd38c7cacbf37db1f2807cd38c7ca23f34e31f2807cdf6c7ca01f23db1f288fc8f6c7cacbf23db1f288fcdf6c7ca
noncomputable def c619trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873902538) c619trlll c619trllr
noncomputable def c619trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f9952fb65e3e6401ed979f99007b65e3e654bed978f99539465e7e643dd1978f995f7465e7e657dd1979f99539465e
noncomputable def c619trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3dd3998f99729c65e7e65ca71978f996e9c65e7e65bbed978f9972fb65e7e65cbed979f996e9c65e
noncomputable def c619trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071979148894) c619trlrl c619trlrr
noncomputable def c619trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071878981214) c619trll c619trlr
noncomputable def c619trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97d394e667e5f7dd3998003d394e66011f4e53998047df74e663e5e3dd3999f978f74e66000f7dd3998f97df74e66
noncomputable def c619trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97807bcb37e5f7dd32ccf97d394cb37e5f4e532cdf978f74cb3228e000120df978000cb33e5e3dd32ccf97df74cb3
noncomputable def c619trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171059392102) c619trrll c619trrlr
noncomputable def c619trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97f29ccb37e5fcbef2ccf97ee9ccb37e5fba732cdf97eefbcb33e5f4bef2cdf97d2fbcb33e5fbbef2ccf97f2fbcb3
noncomputable def c619trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23ca7334c008ee9ccd3000fca7334c003f2fbcd3011e01ef34c003d2fbcd3000fbbef34c003ee9ccd3
noncomputable def c619trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171091930291) c619trrrl c619trrrr
noncomputable def c619trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170972257459) c619trrl c619trrr
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19209342566) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 617655945790) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe539ba7397deefba5f601ee9cbdf771eefca5f74bd394bee83dd00018000), (unpackWindows 12 3 5 0xcbf247e407c80117e5e7cbc047808a228e001c0020000), c619t⟩
theorem c619tllll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllll.values = true := by
  decide +kernel
theorem c619tlllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlllr.values = true := by
  decide +kernel
theorem c619tlll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873969104) c619tllll c619tlllr (by decide +kernel) c619tllll_closed c619tlllr_closed
theorem c619tllrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllrl.values = true := by
  decide +kernel
theorem c619tllrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllrr.values = true := by
  decide +kernel
theorem c619tllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503841430512) c619tllrl c619tllrr (by decide +kernel) c619tllrl_closed c619tllrr_closed
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503853893996) c619tlll c619tllr (by decide +kernel) c619tlll_closed c619tllr_closed
theorem c619tlrll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrll.values = true := by
  decide +kernel
theorem c619tlrlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrlr.values = true := by
  decide +kernel
theorem c619tlrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171059404261) c619tlrll c619tlrlr (by decide +kernel) c619tlrll_closed c619tlrlr_closed
theorem c619tlrrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrrl.values = true := by
  decide +kernel
theorem c619tlrrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrrr.values = true := by
  decide +kernel
theorem c619tlrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33540782654) c619tlrrl c619tlrrr (by decide +kernel) c619tlrrl_closed c619tlrrr_closed
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553076650) c619tlrl c619tlrr (by decide +kernel) c619tlrl_closed c619tlrr_closed
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2397666789) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trlll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlll.values = true := by
  decide +kernel
theorem c619trllr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trllr.values = true := by
  decide +kernel
theorem c619trll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873902538) c619trlll c619trllr (by decide +kernel) c619trlll_closed c619trllr_closed
theorem c619trlrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlrl.values = true := by
  decide +kernel
theorem c619trlrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlrr.values = true := by
  decide +kernel
theorem c619trlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071979148894) c619trlrl c619trlrr (by decide +kernel) c619trlrl_closed c619trlrr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071878981214) c619trll c619trlr (by decide +kernel) c619trll_closed c619trlr_closed
theorem c619trrll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrll.values = true := by
  decide +kernel
theorem c619trrlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrlr.values = true := by
  decide +kernel
theorem c619trrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171059392102) c619trrll c619trrlr (by decide +kernel) c619trrll_closed c619trrlr_closed
theorem c619trrrl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrrl.values = true := by
  decide +kernel
theorem c619trrrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrrr.values = true := by
  decide +kernel
theorem c619trrr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171091930291) c619trrrl c619trrrr (by decide +kernel) c619trrrl_closed c619trrrr_closed
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170972257459) c619trrl c619trrr (by decide +kernel) c619trrl_closed c619trrr_closed
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19209342566) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 617655945790) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 744784477
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320ff80c100c3c300030cfd
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 747984477
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cc3fe33fbcfe3ffbc32f3f40320304030f0c000c33f7c3e
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 757584477
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303f83fe00c83c133f403e0f3000c03300f000c3c300fc00c1
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 760784477
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e33f403203f83cc030400c00c3c3003303c1
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 767184477
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cbc03ecc3f400c10c3f400320cf30f0ccfc330000c000c0f030fc033f3cc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3fcfcf33f33cfcc0ff3fc3cf30333c3cfc3fef03f803fe0c0cc33f3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8386392477
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c300f0c33c03f2000c800f20c0cc0cc103c3000c10003000303c0c00f3000c3030fd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 16066392477
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03230cc0c100c3c300030cfd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 18626392477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff00c8cfdf3f400c00c3c300304c33
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1039040477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303300c100c00f000303c1
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1055040477
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303300c100c00f000303c1
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1061496477
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1061504477
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040cdcf30fcc03040ccc33000c00c0c3030303cc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3f8c33ccc8f3200cb0320cc803e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1061512477
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc003043ff00003000cc033c03cf0000c030300c3c033f0
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0f3e0c0cc0333000c8003e0033403cd03f34033e
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1061568477
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1061576477
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1061592477
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c30333f000c0c300fc0ff0
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04fcc33303cccf300c1
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c635tll c635tlr
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3fec3f83fe30cf03ec0c803ecff40fdc3f43fd00c80fe
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1077440477
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f0403200f80cc00c00f000300c1
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1087040477
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff803e03f8c330f043cc030400c00c03f00330032
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1141464477
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cd00c803e03300c100c00f000303c1
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1151064477
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 2370288477
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100c33030c30c30c330000300330000c0c030c0cc0c00c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300fc00c800f2c03c800cdc0334ccc1033070cc10f3040032
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 3650288477
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000400c100c33030c30c30c330000300330000c30030c0cc3000c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f000c800f2c03c83cc1003370cc1303040cc13330700cd
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 4930288477
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd0330400cd30334000c00c303330000c00330cccc000c1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30330c03f300f033c8ccf2300c800f2303c83033
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 6210288477
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030430c1c0c30c30c00304000c300330330000c0033030cc0030c
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300f003cb00f2300cf00cd000c83cc1c3304ccc1003370032
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8770288477
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c830c00c033000300c1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30fc8c333cccff3
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 10050288477
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830d03343cd0c300c100c0330003000d
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf303c83f230ccff3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 12610288477
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83cd00c83320c300c100c033000300cd
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f30ccf3333ccc0f
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 15170288477
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc00320033430cd003c8030c003040330000c0f030000300cc1
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 16450288477
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0307c30c00c33030c3c007c330000300330000c3c030c0cc3c00c
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc303fc00c800f2c03c800cdc0337ccc1033070cc13f3040032
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 17730288477
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdccc3000c103304030c000c0033000030330c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0fff0330c0fcc0f2000c8f032003c83033
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 19010288477
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3300c0c3330c3cc3f3000c0330ccc000c
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdc304cc1f304ccd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33c3c83f200c833203cb3f2
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 22850288477
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203343cd00c830c00c033000300c1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30fc8c333cccff3
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1093496477
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1096696477
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c330f040cd00c80010c0400c00c00f003300c1
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 1099896477
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1103096477
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303340320038301030400c00c00f003303c1
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 1109496477
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1112696477
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c330f040cd00c80010c0400c00c00f003300c1
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1115896477
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc3c10334032033030100c00f000300c1
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 1119096477
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303340320038301030400c00c00f003303c1
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1125496477
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c330f040cd00c80cc0c040f000c0c3000300c1
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1128696477
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040ccc330c01c3c000c00c303003c300c
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0cdc3340320f073c103070c13304fc1
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1135096477
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 1141496477
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 1144696477
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc3c10334032033030100c00f000300c1
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 1151096477
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f8301030400c00c00f003303c1
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 2370312477
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33070cc10030700c10c304030cc0c30000c000c0c03030030c30c
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccf0032003cb00cd0f30400cd000cb00f2
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 3650312477
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303040cc13000400c1c0304030cc0c30000c000c30030c0030c30c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccc0032003c800cd333043cc1c033700f2
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 4930312477
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f203334cccd000c80cc100334030c000c0000c00304c0cd
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300fcc0cc0333033c8ccf20c0cc3333
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 6210312477
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3304ccc1c030430c103307030c30c30c00c000c0000c00c3000c1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccc300f0c0cc0333c0ccc00f2c03c800320033700cdc00c8c033
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8770312477
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f340320cc80c100c000c0c300cd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf330cc3333cccff3
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 10050312477
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c80cd0f34032030400d00c000c0c3030d
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf300ccc330cccff3
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 12610312477
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200cc0320cc80f203040cd00c000c0c303cd
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f0cccf3333ccc0f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 15170312477
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86b33f3e7e21aca6cf9f86eb33f3e7e21ac80039f80020f9fb4f1bac80039f86eb29b3e7e00080e7ed3c002004db4f35568e7ed3cd55a00014300000000180d57a0000600002000050cd55a04db4f3556be7ed3c
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1baa8003f75ab75e7cfd9410d79f3f65ab7567cfd96add0073f65043401cfd9410d59f3f6586ab3f3fcd61aaa6cff356eab3f3fcd6ad50009b1d00009b3e0440450009b1d6eaa9b3fcd40004fcf841
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd55a04d9eae1aa8000ea7000804d9eadaa380004830435e7cebe88a380004836eaa0003a9c10d59f3afa043401cebeaadd59f3afa04340026b680450000382ab540000e0aadd0009adaab7401cebeaadd79f3afa
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x83e7e7eb002039f9faf556be7e7eb0435e7fb35c10d59fecd7ab75e7fb35f5568e7e7eb043401fb35e1aacfcf6cfab7401fb35e1aaa6cf6cf86aa000db3dbaaa6cf6cf6eab3f3db3eadd59fecd7
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901194131151) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313510993781) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9f873f0136f3e767cc039cfcf4d9e00240018000), (unpackWindows 10 3 5 0x10d55ba86aadd540086aadab5402280020000), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901194131151) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313510993781) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 16450312477
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330700c13c00400c13c304030cc0c30000c000c3c030f0033c30c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ccc303f0c0cc0333c0ccf0032003cb00cd3f30400cd000cb00f2
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 17730312477
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c8f0cdfc3340032003040cc1000c0000c00c3000cd
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfff03f0ccfcf33ffc0cc03333c3cbf0f20c0cc303f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 19010312477
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3f230cc332ff3403203c83cd3337ccd0304030003030c0334fcd
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf33ccff33f3cfc3f
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22850312477
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f340320cc80c100c000c0c300cd
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf330cc3333cccff3
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1141544477
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e30cc0fd00c803e03300c100c00f000303c1
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1093568477
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e03f403203383cc030400c00c03f003303c1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1096768477
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043cc000400c00c00f00fc00cc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803200f40fd0ff400e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 1099968477
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e03f403203383cc030400c00c03f003303c1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 1112768477
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0ce0f380320f040fd00383010f30001003003003c03f003300c1
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 1115968477
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040cc00c03f000303cc
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc0ce00c833200383ce
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 1125568477
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13f300c10f330cc33333cc3030ff000303f000c0c30cfc00cc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03f803ec0fb0fe00c83fdcff40fdcf04fc1c3f7032
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 1128768477
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cf330cc0f30c01c030ff000303f000c3030cfc00cc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f8ffd00c80fe0ff70fd33f4c3dcf04fc103f73fd
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1131968477
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cc3fc3ff000c03f0cfc000c
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc103f70fd0f073c1ff300c1c304fc1
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc3200f8c3efff40320ff73fd3ff4c32
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 1141568477
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8c3300f80fd00c80fe03040cc0f303f000c00f000303c1
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 1144768477
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe30cc03e03f403203f83cc030400c00c03f003303c1
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 1151168477
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330cc0f303f803200f83fe0f043cc030400c00c03f003300fd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1093576477
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 1096776477
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c800e00040c100c000c03303c1
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 1099976477
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 1103176477
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303043c100c000c03300fd
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 1109576477
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1112776477
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c800e00040c100c000c03303c1
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1115976477
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200380c100c000c03303c1
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 1119176477
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803303043c100c000c03300fd
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1125576477
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c0c3000303c1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1128776477
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c330c01030700c00c303000300cc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80fd0f073c13f070fd
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1131976477
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00c83fd33f7cfd3ff40c10f040cc00c000c0f300fd
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef0c803ef0fbcfe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1135176477
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200f80c100c000c03303c1
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1141576477
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c803e03300c100c00f000303c1
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1144776477
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403200f80c100c000c03303c1
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1151176477
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300fd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 2370384477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2c3f70c103f700c00c000c0304032
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 3650384477
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c000cc0070c1
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333cff2f3c83f2cfcbff2
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 6210384477
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c0333fcbff230cc3f2c3f4032c30403000300c103f73f2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 12610384477
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80320cc80f203040fd00c000c0c303fd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf3fcc00f30ccf3333ccc0f
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 15170384477
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc803203f70fd03040300033c0cc307032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1093592477
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380c10f040cc00c000c0f300fd
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1096792477
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f043cc00c000c0330001
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3303cc0ce0ff403200383ce
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 1099992477
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380c10f040cc00c000c0f300fd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 1112792477
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc043cc000400c00c00f00fc00cc
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce30cc00e0f040fd00c80ce
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 1115992477
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c103f43cc00c000c03300c1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3ce0cc800e0338c33
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1125592477
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c133300ccc33000c00c0c3030303cc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb03200fb3fdc3f43fd00c80fe
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1141592477
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff8c3300f80fd00c80fe03040cc0f303f000c00f000303c1
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 1144792477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0fe00c803e0ff80c10f040cc00c000c0f300fd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 1151192477
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff803e03f8c3303f40c10f040cc00c000c0f30032
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 1160768477
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3300f40320038001030400c00c00f003303c1
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 2453440477
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100c33030c30c30c330000300330000c0c030c0cc0c00c
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc300fc03c800cec03380032c00c8ccc1033070cc10f30400f2
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087
