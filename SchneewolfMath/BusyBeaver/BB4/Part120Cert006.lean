import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c579M : Machine 4 := unpackMachine4 4333569217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c30700103043c13fc03f0cfc30f000c00f033c0001
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf000c3fecff8c0303f803ec0f80020ff73fdc00b0fe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 4333889217
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f040c1c3073c1cfc0cf00fc00f000c0c30c3c0ff0
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f803ec0fb3fdc3f43fdc00b0fe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 4334049217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f00200f80fe03043c100c00f0300403d
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 4334209217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303cc0200f80fe0f0403d00c00f00307002
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 4334369217
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c030f0403d00c00f00307002
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 4334689217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f040c1c3073c1cfc0cf00fc00f000c0c30c3c0ff0
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f803ec0fb3fdc3f43fdc0cb0fe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 4334849217
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c0c01
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb0320ff73fd00fb0fe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 4335009217
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c03c003e3c0cbf032003f8003d300c800c1000c000f000f073032
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 4335169217
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c103070c1cf043f0cfc30f000c00f033c0ff0
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb0320ff73fd00fb0fe
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 4335489217
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c103070c1cf043f0cfc30f000c00f033c0ff0
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb0320ff73fd00fb0fe
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 4335649217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f070c133073c13fc03f0cfc30f000c00f033c00c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb0320ff73fd00fb0fe
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4335809217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703dcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03f8cf2cff703200fb0fe
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 4335969217
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cfc0ff00304cf000c00f0c3c03f0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ccf43fdcff703dcf04fc100f433d
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3feccf80fec3fb03ec3cb3f200f833e
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 5613089217
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec00803e03f83fe
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 5613249217
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec00803e03f83fe
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 5613409217
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec00803e03f83fe
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 5613889217
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c0043f0cfc0ff003c30f000c303030c0cf0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd0f073c103070c13304fc1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fe0ffb3fe00fb03ecff4002c0080fe
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cf300c00fc03f0cf
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 5614209217
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c0fe300803ec00c3c100f4c0100c00f00307002
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 5614369217
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f00f80fec00c3c100f4c0100c00f00307002
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 5614689217
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0073f03fc0001c3c0cf000c0c3003c03f0
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f73c103070c10f04fc1
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3fecff800300f80fecff4032c0cb0fe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 5614849217
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec0c803e03f83fe
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 5615009217
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cc0030c00c003e3c0cbf032003f8c03200f04003dcc0040030003c03001003073032
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 5615169217
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec0c803e03f83fe
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 5615489217
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c103070c10f04fc1
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f0fec0c803e03f83fe
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 5615649217
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3004ff0000700133c03f000c00f0c3c33f0
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff73c1c304cc10f04fc1
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030ffb3fe000c0fec0c803ec0fb0fe
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 5615969217
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c0700130073013fc03f0cfc30f000c00f033c0001
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f203cb0f20cc8032c0cb3320ff433dccf403dcf04fc1c0f73fd
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3cc0cc030c0cf03000c3fecff80fe00f833ec3fb003
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcf0cfc3c03cf0f
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 12013089217
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c00300f80fe300c3c100f400100c00f00304002
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 12014689217
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f43fd00f40c10f0433d3fc0cf00fc0f3000c0c3003c0001
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf303cfc3003c30f3c0c003300c0fe00f833e0ff8cc3
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 12014849217
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c30030003c00fe300c8003e0000c003d0030403c10c0040030003c00001cc0040032
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 12015009217
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300c00f03fbc3200f800300c83c100f400100c00f00304c32
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 14572929277
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f33f403e03f80c10f040f000c3c300f3003d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 14572929457
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f33f403e03f80c10f040f000c3c300ff003d
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 14572929477
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfff00c10f043fc00c3c3003c0ffc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fccfef3f403e03fbcfe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 15853089217
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f07c3c1c0307c0c100f07c0f03c00400f0000c30030c03c000c1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff00fef03f83003000fb003e000f7003df000800fe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 15853249217
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f07c3c10030700c100f040001c000700f0000c000f0f03c0f001
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff00fef03f83003f0008003e000f7003d0000800fe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 15853409217
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c13cf0700c100f0703c1f03c0f001000c000f0c03c000c1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff00fef03f83003f0008003ec00f40002c000800fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 15853569217
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f04f3c100f0400c1c030703c1f00040001c000700f0000c000f0f03c0f001
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0ff0003f03f800030c00c003e003fb0002c00f40002f000b00fe
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 15854049217
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3fc00803e03f80c10f04c0100c00f0f00403d
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 15854849217
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c0fc003e300cbc032003f800c100f073001000c000f03c004003d
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 15855009217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c303f000f8f032fc0c800fef00c803c1000f4f001000c000f0003073032
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 17133249217
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f04f3c1c030403c1c0f040001f000700f0000c000f0f03c000c1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff00fef03f830033c008003ec00f40002c000800fe
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 17133409217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1000f403c1c0f07c3c1f03c000c1000c000f0c03c300c1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff00fef03f830033c008003e0000b0002f000800fe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 17133569217
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3df0f04f3c100f0400c1c030703c1f00040001c000700f0000c000f0f03c0f001
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff303ff000c0003c000c3003c03f8003e003fbc0020000b00023c00bc0fe
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 17134369217
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c030f0403d00c00f00307c02
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 17134849217
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c303f000fbc0323c0c800fe000f400c100f073001000c000f0fc004c032
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 17135009217
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c030f0403d00c00f00307c32
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 17135809217
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe300c03df0c80c100c00f00f0403e
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 24815009217
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe0fff800fe03fc8003e0c3f803c1000f40f01000c000f00030403f2
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc00ff0c3fc303f00f0c0fc33c0fcf0ff
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 493105457
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c03c30b0020308cc200f40c1c30703c00c003c300703d
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 493105477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0fb0c230080c2330803dc304cc1c0f0030c0c003c030703d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 493105597
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c003c0c0403d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 493905217
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03330c03e0cf8c0300f433d00c033003040c2
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 494705237
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307c0c00c303030300c1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8cf2c0f40f2c3cbcf2
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 494705257
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03070c100f4cccf330c0c00c0c30f033001
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300f3f23fcbff233cbcf200c80f2c3c83f2
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 494705277
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc30403dc0f4cccf330c0c00c0c30f0300c1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300cff2ffc803ef3c83f203cb0f233cb3f2
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15855505217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2fff70320ff7c3df3f4ffd0f07c010307cf000c0cf00fc003d
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe00f80fef3f8c03
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 18415505217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3d03c803e0f0403d00c03f00304c3d
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3ff3f83fe300fc3f
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 493113237
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c000c0c0403d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 493113257
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c002030803e0c040c100c000c000403d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 493113277
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0c200f8c03030403d00c000c0c04002
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 493113297
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3030803e000c0c100f400100c000c0c04002
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 493113337
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c000c0c0403d
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 493113357
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c002030803e0c040c100c000c000403d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 493113377
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0c200f8c03030403d00c000c0c04002
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 493113397
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3030803e000c0c100f400100c000c0c04002
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 493113457
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0304c0c130c04330100304300100c04003c000c30030c00f30301
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c33030f003e0c00c00c3c0308c0c2c00f4c00200308003e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 493113477
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc008c33d0c008c03dcc304003d00cf400c130cf00301300f00030300c0003c00cf030c1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc30330c3cc30c30f30030030f30c3300fb3cc2000f80cc20c30b30c20f3083003
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 493113497
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c003c0c0403d
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 493113557
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c003c0c0403d
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 493113577
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c003c0c0403d
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 493113597
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c0c100c003c0c0403d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 493273217
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e300c03d00c030103040c2
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 493433217
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e300c03d00c030103040c2
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1773593217
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8c03030c03d00c030103040c2
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 8173593217
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8c03030c03d00c030103040c2
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 493913217
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330cc0300f833e3c0c03d0cf430100c033003040c2
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 494713257
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3301c0c04c301300043ccccf33003010c330330cccc30300c000c03030cc03330cc
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf7033dc00f4ccc1000f4c03dc03073f0100304cf0103c070f010fc04c0c1
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfb003ec0fc8ccf200fc8c3f2033cb00f2303cb0032003f700fd003cb0cf2
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0cc3c3cf30cccc30f30c03c30330c30c3cc30f00c30c00c00c33030f0cc3
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0x330ccc00), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 494713277
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccccc303f0ccfc33300c000c330300c030330c
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd30cf40f3d33cf4c03d00c0400c1000f4033d
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3e000f8c03e30cf8ccf2003c8c0f2033c8c3f2
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c30f30f3cc30cf0f30c3cc00c00c30c30c0cc3
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 494713337
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0f200f8c030c040c100c000c303003d
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 8174873217
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0c3330cc0300f833e3c0cf3d30f433d03040300cc030100f40f2
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8175033217
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf833d3cf40f2030403d00c03300c04c3d
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3330fcc3f00cf030cf8f3e300ff03
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1775193217
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d3f070c1330403d3c04301cc0733000c3030c3c00c1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30cf03030ccc3c3f833eccf803e03cb0f2c0f8c03
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 17135513217
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc00c00c300ff8003e3c0f830033c0f40fc1000f40301000c003f00030400f2
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1775673217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f73c133043c13f040c1cc04f01c3c0030c0c33300c070c1
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0f030cc033c0f0c303f833eccf803e03cb0f2c0fb0fe
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 3182609217
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f0c00c003e00cf830c30033400c1033040330000c03030000040032
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 3182689217
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3f0703d0f040c1c3073c100073f03fc0cf000c0c300fc3001
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfc03cc03003cc0f0ff80fec3f80320ff73fd00fb3fe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 3182697217
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3000040c1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300c00fc03c0fec3f403200fb0fe
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 3183361217
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c3001
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f0fe00c803e03f8c03
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 4462689217
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f73c13f070fdc304ff003043f000c0c30cfc03c1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f00f300c00f303f0fe0ffb03ec0c803e03fb3fe
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 4462697217
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdcf04fc103f70c100c0c3003043c1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f0fec0c803e03f8c03
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 4463409217
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10fc33f03fc00f0c3c333000c03303cc0cf0
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb3cd00cb03203370cd0f073c13f043cd
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03ec3c83f2cfc833e
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c30fcc3cf0f003f00f3c0ccc33f0cc0f
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 4463425217
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc803c100f340fcd033c03ff0000c000f00c3c000c1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c30030003c300f000f800fe03cc8c3f233fc80cfe
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 4463489217
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f00f300c00f303f0fe0ffb03ec0c803e03fb3fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 9582609217
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400103040cd3cc0cf000c0c300cc0ff0
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3003cc030cc803e0cf8f03
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 9582689217
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f43fd00f40c10f0433d3fc0cf00fc0f3000c0c3003c0001
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3c00f303cf0f330cc033c0c0fe00f833e0ff8fc3
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 9582697217
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0fe00c803e300c3c100f400100c0c3003040fd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 14703377217
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0400dc3043c1cf070f00007c3000c0c3003c00c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff0fe300c03f00c803e03370cd33340fe
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 14700849217
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff00304f3000c0c300cc0cf0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 14701177217
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00080c200f80c1003400100c0c300c040cd
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 14701337217
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0c100c0c300c040cd
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 14701497217
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0c100c0c300c040cd
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 14701817217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3430103040cd3cc0cf000c0c300cc0ff0
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc030f0803e0cf8f03
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 14702777217
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100373013c040c1c004c0100c0c300004301
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f200f8c0300cb03230340cdc3340f2
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 14702937217
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa6d1ce7356b5ae739cd400551ce735029ae739cd40004e8e5290014e739cd54d6b9ce7350000e7394a40000003201000009d14454d880009980000000060004880009986b62000266000051ce529
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5a004e914002000048e029a004e915ad682747350008004e9154d68013a45029a09d1cd5ad6ce8e735001409d1cd40a6ce8e7356b5b4739cd40054e8e735535b3a39cd54d68274735
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432054720309) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29a09d1ae94d682746ba6b5b3a39ae80a6ce8e6ba535b3a39ae800502746ba6b5b4739ae80a6d1ce6ba535b4739ae9ad6b9ce6ba029ae739ae94d6b9ce6ba00154739ae80054e8e6ba
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x535a001a29dad680068a70008001a29d4d480003036b520000c0c0a680068a76b5a004db480a680136d2535a004db49ad680004ce029a00013394d680004ce0014004db480448000303
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844288374458) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1402791610) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13a00139d1d4739ce70000), (unpackWindows 6 3 5 0x1ad6a9ad029a00280020000), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432054720309) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844288374458) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1402791610) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 14701185217
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e300c0cd00c0c300304302
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14701345217
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e300c0cd00c0c300304302
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 14701825217
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c10334cf000c0c303cc0ff0
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14702785217
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cc103370c100c0c300304cc1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc03eccc8f32fccb03e
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 14703425217
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0033c03cf03f3c030f0000c030303c0c0f0f0
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0c33403cd0cf3403c10ffc0fff00030400cd
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3003f80cfe0c00c033e00cc80f32000f80f3e
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc303f0cf0c3fc3000fc033f
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14703585217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c10334cf000c0c303cc0ff0
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 14703457217
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0304c3df0f7cf000c0c3033c3c01
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e300fffdf3f43fd3ff7032
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 14703937217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf3c3c0100c0c3033c00c1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc300fc33f00f8c033ff7ffdc0c8cc3
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 14700929577
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfc0f0f0fcfc3f003f0000c03030fc0c0f03c
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fefc3f4003e0c3f800fdfcff000c103f04f0fd
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030fff8fffeffffbf3fe00ff833fe3cff80ffe
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 14701905217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc00c103f4f3000c0c300cc0cf0
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 15981809217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdc008cc103070c10334f30300433000c0c30ccc0f01
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0ff33e300f03ec30803e0cf8f03
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 15981825217
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334c0020cc0400c10033433300c0040c30000c030300f0c03c01
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc30030f00c330333308003e00c08c302303080c3e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 15981905217
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x47c0000808400008d20c4018153c00006065d957000018197655c00064580011f000191800000000000c000000463483008153c0006458000000000c401
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x47e0000006020001001918df553d800000602957600000180a07650064635d75d5c00062d16075700018b4575d9401918d74011f1918e069
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 554244061291325) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7e0746463765847e00064558e75d746463765a075d1918dd9675d74018b957a075d0062e55e0001118d2343800001918d21211f8064637559f81d0062e55e
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1f81d0064578f004346463692dd75d0064578f81d7401915e3c000446369f3775d9400065cbe07650001972f0001000087cddf81500018f47
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1155346204675) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872526) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x6463463480191000180000), (unpackWindows 12 3 6 0x81d95d76511f80011f7e076075d75d75d9577e056054f000100000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 554244061291325) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1155346204675) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872526) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 15982609217
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccdcf304c0cd0330430c1cc3043cc1cc00733300c0040330000c330300ccc000c1
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033fcf30f30c30f30c003fcc00cc33e0c00cc03e300c8003e00cf830c3
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 15982625217
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc13f070c1f0040c13304ff0ffc0cf000c0c30f3c0c01
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32ff370320cc83cdcf370cdf0340cdf334fcd
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03330f3fefcfb0fe300c33eccf8c3e00fb03ef0f8f3e
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffccfcf3ffcfcc3ff0fc03f3f0ffc3c0fc33f
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 15982697217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c100c0c3030070c1
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0fc0fec3f703200fb0fe
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 15982713217
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c032000fbc0fd3cf04c0fd300c800c10cf043001000c330303c00733c1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff3f3f03cfccf3ff3cfcf3c3000fc33c3f03f83003ccf0f303f
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 15983425217
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x71e3201013200034860ba8000201d2ea0000804000000320182ea001da434ba800769000000000600000378f18022ea001da4004c80076e8
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000058e0008de3d6388ba80ed8715d480000e0899d0000382ac1603b79573a580ede55ac3203b75273ac80edd49011603b795400200ede65
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20536286537) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458000403ac160002a7c99d00075b68674001d6db59d00075b6867476f2ebb59d1dbcbae000876f2eb97581dbcbae267476f2eb975800075b6
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xceae03b65cf59d1db2cdf012e03b65ceb0b80ed9735d6076cb37c99d1db2cdf000800232bc0459dbcabf000876cb37e19d1db2cdf
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3549119384223) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31180690) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dbc6f1e03b40038000), (unpackWindows 15 3 5 0x1acea19d133aceb3586404ce97582ea45d5758674bac16022c0020000), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20536286537) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3549119384223) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31180690) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 15983465217
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0300fccfec0c803ef3f8ffd03043fd300403033c3cf0f007ffd
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 15983505217
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff70320ff7c3df3f4ffd0304c01f007cf000c0cf00fc03c1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff300cffefffbcfe03f8cfe0ff803f
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 15983689217
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbcc1f03703203070c100c30303004cc1
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03fc0fccff3ffbffec0f83fecff8c03
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 15983841217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fcc03330f03f00f8cc1c0c80c100c0c01c30703e
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 17261761537
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0203043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fc03f30fccff300c3fefff80fe00fbc3ef3fbc03
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 17261761577
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc300fcc0300f833e3c0c0c23008f020cf00300cc003c0304cc2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 17262697217
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef0f8c323ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc0300ffffef3f83fe300cc3f
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 17262705217
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc3200f8cfd00c3c300307cfd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc033ffbffe300c03f
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 17262713217
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc03ff3f8c03f0fc03e30cbc3233f4030f0c00c1f3f4cfe
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 17263361337
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc83cc00c033003300c1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0300f833e300ccc3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 17263361377
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8fccff300c13333ccc00c00f003303cc
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cfbff200fbc3e33cbcf20cc8f32fcc8ff2
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc33f0cf03fc0ccc3fff8c0303fbcfe0ffbc03
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f00fcc3ff0fff3f
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 17263361537
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3200f83c1fff00c130cbcfc0ff00fc00c03f033f0ffc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcc03f00c3fe03fbcfefff803f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
