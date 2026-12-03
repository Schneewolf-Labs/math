import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c581M : Machine 4 := unpackMachine4 8812641467
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fccbc320cc8cf20f07f3c000433c00003003cf0032
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe03cfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8812641527
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00000c00f00f3c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc83013ff3ffc00043c1
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3ef3c83f2ffcbc3e
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0f30ff8ffefff83f3
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 8812641547
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf040c01033040f3c000000f0000cf00001
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc83cf23f3c830f23c0c8033203cc8f0f2
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c583tll c583tlr
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf03f3c30cf003cc0cf300f3c00fe03cf83f3e00cf83ff23ffc8303e0ccf80cfe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 8812641567
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03c8332fccbcf200c80010f04f3c000033cfcf3c32
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f30fcfccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 8812641587
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3efccbc320ccbcf20f07f3c000433c00003003cf0032
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 10092689207
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff323c3c8fc323c0c80c323ccc8030d03c340001000000c0000f040032
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf033f800f30f33c333e0fcf8303e3cfc8fff20f0f800fe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 10092729207
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3333fc3230f80fe0f0433d0000cc00004032
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 11372641207
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833effcbcf23fc8c3efccbc320cc83c1000000100c8cf2
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3c3fe3ff8cfefcf80fef3fbffe
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 12652641207
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f320f0403200000010304c32
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803ef3c8ff2ffc8c3e
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33303cc00f3ffbffe33fbcfe0ff8033
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0c3cf0ffc3cccf
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 15212641247
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f070010003c0c00043c1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f333ff0fef0c8c3e03f80f3
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 15212641287
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040320f073c13f070013307c0c0000c0c0007cc1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc3cc0ffc3ff0fec0ccc3ef0cb03e03f80f3
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15212641327
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccfff0c8c3e03f80010f04c0c000000cf030032
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 15212641527
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c8301fff00010f07cfc0ff3c3c00003c033f0ffc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f33ffbffe0fcccfef3fbc3e0fc8c3e03f83fe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 16492729207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0fef0c8c3e03ccc3df0f40010003c000f04032
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 21612641227
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccfff0c8c3e03f80010f040cc000000c0f30032
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 21612641267
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f30f0403200003cc0007c32
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 21612641327
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00003000033c0c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83c13f33fcc0004032
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c597tll c597tlr
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0f33ffbffe33ffcfe03f8cfe3cfbff230fbc3efcf83fe
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 21612641367
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010f04fcc00003c00f33fcc
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf20ccbf3203cbcf2
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff80f30fcfcff
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 21612641387
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13f33fcc0004cccf3303c000000c003303cc
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f03cc3f30cfc0ff
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 21612641467
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fccfef0f80fef3fbc320f04032fff00000ff0ffc0004c3e
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 21612641487
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f30f0403200003fc0007c32
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 21612641527
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20f04032f0cbffc00043fc00003c03ff0301
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe03cc3f3f3f83fef0f80fe33f8ffe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 21612641567
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8032f0c83f2fff000100003fc3ff03c1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f30fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 21612641587
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230fbc320f0403203cbffc00043fc00003c03ff0301
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0ffcffefffbcfe03f8cfe0ff80f3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 22892689207
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80fcd000c8f0320300403c1000000f000000403cd
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff003cc0cf30c3fc00fe3ffc8303e0fcf80cfe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 24172641207
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fcffef3f83fefff80fe30fbc3e00c800000043c1f0c8cfe
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 25452641207
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3e03f8cfe00cbc3200000010f04c3e
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f33ffbffe03cccff
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 2415857207
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccc0f03f8032c0c80f303343c10034001000300030043cd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2415865207
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc0fc0c80fe03cc3c10f3400100030003004032
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 2415889207
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd030043f0100f04cfc0000040f0000000c00030f003001
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3f0f0c3cc0cf30ffcc00fe033f8c3f2300c80f3233fc800f3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 2415905207
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd000c83f0100f0403cd33f00000100000c00030f003001
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0fc3c30f3033cc3ff3003f80cfe03cc8c3f233fc800f3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 2415913207
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200f0403cd03f34300100000c000000040cc1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c33f30ffcc00f303cf800fe03ccc30f3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 2415937207
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f07c3d33f4c0100030000007c01
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cccf3f3cf0323ff7ffd00c80fe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 2415945207
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff4c0100030000007c01
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303fcfec0c80fe33f80f3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 3695841207
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f03fb0fe03cf3c13f0700100000010f04032
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 4975889207
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04001c004c010c0330000030003000f00
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd00c80cd3f0400dc0370cd
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ffb03ecccb0f2cfcb33e
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf33ccc0f3c3ccff3
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 4975969207
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd0ff73fd0cf733d0f073c13f040fd
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe0fcb3f2ccc80f2c3cb03e
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f33cc3f33ccc0f3c3cf3f3
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 6255889207
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfb332c0c833200f83cdcf340cd003700dc334032
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f303cf3333ccf0f330cc033c0cc3fe03fb0fecff8333
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 6255969207
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 8815841227
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 8815841247
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 8815841267
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 8815841327
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 8815841347
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8815841367
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 8815841467
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03ccf3203f8c0f30c83c100c803c00003000004332
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 8815841527
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320c043c100c833c00000c000f0001
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30fc80fe0ff83f3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 8815841567
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c3f30ff80f3303c0f200c8332000400000f033c0f040fe
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 8815841587
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000003c0004032
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 10095849207
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc00d00000010f04032
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 10095929207
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80fe03cc3c10000c00000403d
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 15215857207
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3fc3f803203f80f33f043c1cf040010003c00c004c0d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15215865207
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc3fc0c80fe03ccc0d0f340010003c000f04032
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15215873207
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0d3f043c1cf0400dc3070010307c000000c000004cc1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0f3c0ccc33c3cc0fec3f803ec334032c0f8033
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 15215897207
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f0400d0003c000004c0d
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 15215905207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f04c0d3c37cc00003c00fc00001
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcc330cc803e03f8f33
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 15215913207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd000c800cd00034300d00f3400c103304f0000000030000000403c1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c0fc33f3003cc30f30ffcc303300ccc00fe00cf80f3e000cc0f33
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 15215929207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc3c10003c000004c3d
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 15215937207
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c010003c0000043c1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cccf3f3cf0323ff7ffd00c80fe
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 15215953207
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cc03203f80f333f4c3df0f40010003c000f07cfd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 15215977207
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 15215985207
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc3c10003c000004c3d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 21615841227
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc001000000c03303c1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 21615841287
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83010f0403203303cc00000c00f00001
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03f83fe03ccc3f
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 21615841327
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33203f80f300043c100003000330032
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 21615841347
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303f83fe0fcc0f20f04032000400003303cc0c043f2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 21615841367
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0fe03ccc3f0f0403200000cc0004332
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 21615841487
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 21615841527
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83010f043fc00003c003f0001
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30fc80fe0ff83f3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 21615841547
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 21615841567
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fe03ccc3f0fc83c100c83fc00000fc00040fe
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 21615841587
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ff80f330fc3c100c83fc00000fc00040fe
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 24175841207
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f80f30f040000004032
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 25455841207
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc0fe0ff83c1000000100c80f3
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018
