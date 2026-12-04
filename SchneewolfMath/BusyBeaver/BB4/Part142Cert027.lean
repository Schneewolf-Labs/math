import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1578M : Machine 4 := unpackMachine4 21327995217
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0003040ff00ffc33ff00cfc333f0000c030f0cc3c0f3f0
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e0cc3b303200cc80f3233ff43ffd00ff4c3fd03ff73ffd
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf330fccffce300ccc0f33cf383fcecc33833ceccf3b3fce
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3ffcc3fff0ffc0fff300fcc0ff33fcc3ff3cffcfc0ff
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 22607843217
noncomputable def c1579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccb30323cf07f3c100ccb30c10cf0700c1000c000c10c30733c1
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0e33c3bf30eccc38f30e03c38c30ef0c38030e0c03b300ec0c38330e
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1579tll c1579tlr
noncomputable def c1579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33ccc0f3003cf00f3f03cc30cecc338ff0e0fc3b3f0effc38c033
noncomputable def c1579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff30fcfc3f3300fffcf300fcf3cf3f33cc3cf33f3cf03f3
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1579t⟩
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tll.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlr.values = true := by
  decide +kernel
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trl.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trr.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 854339437
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f4c3d3cf43320307c01fc04f3000c0c3000f3cc1
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 8534243497
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c38c0ef03bcf20ccbf32ffc80c13cf3f3cf0f003000f0c3c0cf3c32
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcfffcfcf33fccccf03ccf33fcccc33f33bfcef0cccf3
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 11094243497
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333cc330c38f0e3ccfff2fccbcf2f0c803000f00c10cc8c0e
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 21334243497
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0f333fcc333038f0e3ccfcf20ccbf32030403000f03fcf0cbff2
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 23894243497
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8332fcc80c100c033000f3c32
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcc333038f0e0f38f33
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 857531237
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x73f03030f0cccc0f3000c303030c30f0
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e0c38f0e03f40323304fc100f4332
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 857531277
noncomputable def c1586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3d3cf7f3d030403d0004c01f004c3d
noncomputable def c1586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1586tll c1586tlr
noncomputable def c1586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b332c3c800e00cb032f3f4ffdfff4332
noncomputable def c1586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bccef03b30e3c380f3
noncomputable def c1586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1586trl c1586trr
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tll_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tll.values = true := by
  decide +kernel
theorem c1586tlr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tlr.values = true := by
  decide +kernel
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1586tll c1586tlr (by decide +kernel) c1586tll_closed c1586tlr_closed
theorem c1586trl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trl.values = true := by
  decide +kernel
theorem c1586trr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trr.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1586trl c1586trr (by decide +kernel) c1586trl_closed c1586trr_closed
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 857531457
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f7cc100f4332fc04f3cf004f3000c0c3030f00c1
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 14943939217
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380f30cc8f3d03f4c0ef307f010304f3000c0c30f004c3d
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 16223851217
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13034f010304cc1c3c33f000c3030ccc0c01
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcf0e00cc0f30038c0e30c83323cc830e
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 870251237
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323cf3433cdccf37f3cd00304c0ccf0333f0f0000c0f0f0c003300c1
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cc3cf3333cfccf3cf3cff33e033cf333ef0cc8333e3ccfb0cf3
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 870251257
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323cf3433cdccf37f3cdc0307c0cc00307f0f0000c0f0f030333000d
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cc3cf3333cfccf3cf3cff33e033cf333ef0cc8333e3ccfb0cf3
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 870251337
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c000cc030f3000c0c30f0c3f30
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8ccdc3300c10334fcd
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 870251357
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330001c03030ccc33f30f3c3c3000c0c303cc000c
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc33200f8c3e3334fcd3c040c10334032
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 870251457
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc0030400fcc03f0c0fccc3c0f0f0000c0c0300c3c3f0f0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf34c3cdf0f3433cdcc03403cd0c30730c10c03703cd
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfb033e30cfbc33e30ccbc332fcf340332c0cc8033e
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf33ccfbf33e033cfccf3
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 870251537
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333c03f0ff0ffc303c33c3cf000c3c30fcc03f0
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03ccfcd0cc8c3e0f04ccd0ff33fc03043cd
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 870251557
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fcc0f333c03f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f30cc8c3e0cf8ccd0f343c10304cc13f04fcd
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 870259217
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d30337000d0030700c130037f0f000007f030000c0f0303c3c30001
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03200ccb0032fcf340032300c833cdccf34f0cd0c33730cdfc334f3cd
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cff33ecccf8f33e003ccf03efc0f8303e30ccbc332cc0f8333e
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccf0f30c3cf30f3fc3ccccf3
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 870267237
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c10c304300ccc03000c1cc3c0f0f0000c0c0300c3c3f0f0
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8f3cdfcf340332f0f3433cd00f3703cd30f3733cd
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fb333e3ccfbf33e30cfbc33ef0cc8033ec0cf8333e
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf3303fbc0fe033cfccf3
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 870267337
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe033cc003e0cf3403320ccfb300c00304f0f0000c030303003000cd
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 870267537
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f03ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff333fc03ff0c3fc0c3f330fc00ff033fc
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1600tll c1600tlr
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0ffe33ff803fe0fcf8c0fe30ff80f320ff3403320cf373ffc003040fc103f34333e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 3430275217
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c340c1c30400df3c000100c3c30fcc0301
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb03230c83323f37fcd0334ccdf334032
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc0330ccc0f3f0f8f3efcc8cf230fbf3e
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cfcc3c0cf003f00f0c3f0cf
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 4710275217
noncomputable def c1602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33700c10033700cd3c3c3f0f0000c030303c0c000c1
noncomputable def c1602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fb033230ccbc332000cb0032ccf34f3cdfcf340332
noncomputable def c1602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1602tll c1602tlr
noncomputable def c1602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf00f3303cfc0f33ccfbf33ecc0f8333ecccf800f3
noncomputable def c1602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033c000f3003cc0cfcf3ccfcf3333cfccf30f3cffcf3
noncomputable def c1602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1602trl c1602trr
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1602t⟩
theorem c1602tll_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tll.values = true := by
  decide +kernel
theorem c1602tlr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tlr.values = true := by
  decide +kernel
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1602tll c1602tlr (by decide +kernel) c1602tll_closed c1602tlr_closed
theorem c1602trl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602trl.values = true := by
  decide +kernel
theorem c1602trr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602trr.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1602trl c1602trr (by decide +kernel) c1602trl_closed c1602trr_closed
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 5990275217
noncomputable def c1603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc304ccdf337cf000c3c30fcc00c1
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf230f8f3230c8332cccbf32
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1603tll c1603tlr
noncomputable def c1603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3f3cc0f3fcf80330ccf0f3
noncomputable def c1603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3fccf0f3f0cf0c3f30f033cccf
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1603t⟩
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tll.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tlr.values = true := by
  decide +kernel
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trl.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trr.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 8550275217
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c00c10334f3000c0c30f0c3f30
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3c0f30cc8c3e3cf800f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 9830275217
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3004f010307f30f3c3c3000c0c303cc0001
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fc33c00fc03c30f30f8f3e00c833200f80f3
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 11110275217
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f37cf000c3c30fcc00c1
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033c0f33cc8c3e3cfb00f
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 12390275217
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc8fcd0304ccdf3c0030f0c3f30ffc0c32
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cfcc3c0cf333f00f3ccc0f330ccc3e3cf80330ccc30f
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 16230275217
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c307f3033c3c3000c0c303cc3cf0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccbfcdcf34fcd30c8ccdf3340cd3c37f0dc3343cd
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333303cff3eccf8f3ec0ccc3ef0f803efcc8cf2c0f833e
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc3fccfff3fc33fccfc03f33cfcf3c0fc0ff
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 17510275217
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff033ccc03fcc0fb303200cc8333e0cf3430cdcc334f0f0000c0f0300030733cd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 18790275217
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdf3c00c100c3c30fcc30c1
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbf320ccb3323ccbcf2
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33cfcf3c0fc0f3f0ccf33fccf0f3
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc0ffccfcf3ffcff0ff
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 21350275217
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13334ff0ffc00c133c3cf000c3c30fcc03f0
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3cf80f33f3433230fb03f
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 22630275217
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04ccd0304cc10f07cf03fc3f3000c3c3033c3ff0
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fcf3e03ccc3e3f343320cfb03f
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 870291237
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8fcd0f04ccd0cc830c0fc3ff003c0030f0c3f30f3c00c1
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 870291257
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8ccd3f34c3e0307ff00c33f3000c3c30f3c03c1
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 870291277
noncomputable def c1615tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc333303ccc00330000c33030fc0c03330
noncomputable def c1615tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc33cf03f3c330f0cfcc0ff30ffcc0f0f0
noncomputable def c1615tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1615tllll c1615tlllr
noncomputable def c1615tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c30030c30c30f00ccffc0fff0cc033f00c
noncomputable def c1615tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc33cf0ccfc300f0cccc30f30cfcc30cf0c
noncomputable def c1615tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1615tllrl c1615tllrr
noncomputable def c1615tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1615tlll c1615tllr
noncomputable def c1615tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf33fcccccf333ccccc330f0ccfc330fccc
noncomputable def c1615tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334c0cdf033400c1cff30ffccfff300cc1
noncomputable def c1615tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1615tlrll c1615tlrlr
noncomputable def c1615tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c83fcdcff34cfcd0cf3733cdf3f34c3cd3f337fccd0f3340ccd33337cccdcf337c3cd
noncomputable def c1615tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1615tlrl c1615tlrr
noncomputable def c1615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c1615tll c1615tlr
noncomputable def c1615trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80cf2c33c8c0f200cc800f2c03cbc0f2
noncomputable def c1615trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcb0ff233fcbc3f200fcb03f230fc80ff2
noncomputable def c1615trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c1615trlll c1615trllr
noncomputable def c1615trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf8333e33cf8c33ef00f8f03efc0fbc33e
noncomputable def c1615trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33fbf0fe333fb30fe303fbc0fe0c3f8f0fe
noncomputable def c1615trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c1615trlrl c1615trlrr
noncomputable def c1615trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1615trll c1615trlr
noncomputable def c1615trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff833feccff8c3fecf3f8fcfeff3fbc3fe
noncomputable def c1615trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cffffe0c3cf3ffe33ffbcffe0fff8fffe
noncomputable def c1615trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1615trrll c1615trrlr
noncomputable def c1615trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff303fcccff30ffccf3f30cfcf33f330fcff0f3033cc03f3f0fcff3f3
noncomputable def c1615trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1615trrl c1615trrr
noncomputable def c1615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1615trl c1615trr
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1615t⟩
theorem c1615tllll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tllll.values = true := by
  decide +kernel
theorem c1615tlllr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlllr.values = true := by
  decide +kernel
theorem c1615tlll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1615tllll c1615tlllr (by decide +kernel) c1615tllll_closed c1615tlllr_closed
theorem c1615tllrl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tllrl.values = true := by
  decide +kernel
theorem c1615tllrr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tllrr.values = true := by
  decide +kernel
theorem c1615tllr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1615tllrl c1615tllrr (by decide +kernel) c1615tllrl_closed c1615tllrr_closed
theorem c1615tll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1615tlll c1615tllr (by decide +kernel) c1615tlll_closed c1615tllr_closed
theorem c1615tlrll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlrll.values = true := by
  decide +kernel
theorem c1615tlrlr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlrlr.values = true := by
  decide +kernel
theorem c1615tlrl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1615tlrll c1615tlrlr (by decide +kernel) c1615tlrll_closed c1615tlrlr_closed
theorem c1615tlrr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlrr.values = true := by
  decide +kernel
theorem c1615tlr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1615tlrl c1615tlrr (by decide +kernel) c1615tlrl_closed c1615tlrr_closed
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c1615tll c1615tlr (by decide +kernel) c1615tll_closed c1615tlr_closed
theorem c1615trlll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trlll.values = true := by
  decide +kernel
theorem c1615trllr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trllr.values = true := by
  decide +kernel
theorem c1615trll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c1615trlll c1615trllr (by decide +kernel) c1615trlll_closed c1615trllr_closed
theorem c1615trlrl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trlrl.values = true := by
  decide +kernel
theorem c1615trlrr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trlrr.values = true := by
  decide +kernel
theorem c1615trlr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c1615trlrl c1615trlrr (by decide +kernel) c1615trlrl_closed c1615trlrr_closed
theorem c1615trl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1615trll c1615trlr (by decide +kernel) c1615trll_closed c1615trlr_closed
theorem c1615trrll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trrll.values = true := by
  decide +kernel
theorem c1615trrlr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trrlr.values = true := by
  decide +kernel
theorem c1615trrl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1615trrll c1615trrlr (by decide +kernel) c1615trrll_closed c1615trrlr_closed
theorem c1615trrr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trrr.values = true := by
  decide +kernel
theorem c1615trr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1615trrl c1615trrr (by decide +kernel) c1615trrl_closed c1615trrr_closed
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1615trl c1615trr (by decide +kernel) c1615trl_closed c1615trr_closed
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 870291337
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3323334fcd30fbff00c33f3000c3c30f3c00c1
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 870291357
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e00c8ccd3f343320007ff00c33f3000c3c30f3c00c1
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 870291377
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8fcd00c8c3e0307ff00c33f3000c3c30f3c0ccd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 870291437
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8fcd0304ccd0f34332
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 870291457
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf8fcd3f04ccd0f34332
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 870291537
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3f343c133343320cf3cf0ffc3f3000c3c3003c00c1
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 870291557
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3323334fcd30fbff00cf3f3000c3c30f3c00c1
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 870291577
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f303c8c3e3334fcd0cc8f3e
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 870291597
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3323334fcd30fbff00cf3f3000c3c30f3c00c1
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 870299217
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e00c8ccd3f343320307ff00007f3000c3c30f3c030d
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 870307217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf83320f34fcd30f80c13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 2150315217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e03cc3323334fcd30f80c10fc3ff003c0030f0c3f30f3c03c1
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 3430315217
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc30f30f8fcd0cc8f3e0f07ff00307f3000c3c30f3c0ccd
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 8550315217
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30c3cc3e3f343323cfbff00307f3000c3c30f3c0ccd
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 9830315217
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf80f30cc8fcd00c8c3e0307ff00007f3000c3c30f3c0ccd
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 11110315217
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc30f30f80320cc8f3e3337ff00307f3000c3c30f3c0fcd
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 12390315217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ccd3f34c32f3c3ff000c3c30fcc00c1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30c3c0cf3cf803333c8ff230f8333
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 16230315217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc13337ff00304cc133c3cf000c3c30fcc0ff0
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcf3e0ccc0f33fc8c3e3f3433233c833e
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 21350315217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80f30cc8ccd3f34c3e0307cf0ffc3f3000c3c3003c03c1
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 22630315217
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcc3e3f343323cfbff00307f3000c3c30f3c0ccd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 25190315217
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcc3e3f343323cfbff00307f3000c3c30f3c0ccd
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 870331337
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc000c
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8ffdf3300c133f4332
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 870331537
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33230f8f3e0f04cfd3ff3ffc0304ffd
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 870339217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40c1f307c3df3c3c0100c3c30fcc3f01
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f8f3efcf8332f3f4ffdfff4c3e
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 870347237
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd00304f0c1fc307f0f0000c3c0303c3c3f00c
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0fefc3f8f33efcff403320ccfbf33e
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 870347337
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c0cfc300c1f3c000c00c3c30fcc0c0c
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cfbf3ef3f8c3e3ff7ffd0ccbc3e
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 870347457
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307c01fc040c1f3c3c3c00c3c30fcc3f3c
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3efcfbcfe0cc8c3ef3f4ffdfff7c3e
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 870347537
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe03cff3ef0f8f3ef3fbffd0ccbcfd0f04cfd3ff4c3e
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 3430355217
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf40c1c30403df3c300100c3c30fcc3301
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdc3f4cfdf3f4c32
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3303cf0f33cfbf3ef3c8c3ef0f8c33
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffc3c0cf303fc0f3c3f0cf
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 4710355217
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc032fc3f433fdccff400c1f03f7f030000c330303c3c0f0fd
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03cf0cffc3cc0cf3cc03c30f3cc3cff03ef00f8f03e0ccf8f0f3
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 5990355217
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffdf3c00c100c3c30fcc30c1
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbf320ccb3323cc8cf2
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33cfcf3003c0f3c0cc333cccf0f3
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf333fccf0f3c0cf0c3f30ffc3f0cf
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 9830355217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4333d3ccf7f33d00304f03d000c3f0303c3c3f03d
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ff0f3033cff00f0ccfbf033fc0c80332fc0f8f0f3
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 11110355217
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3fccf03ccc3e3cfbc0f3ff40c133f7f3000c3c30f3c0332
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 12390355217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83323ff4c323ccbff00307f3000c3c30f3c0cfd
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfff3c0cf3c3ff0ff33c00f303c3333cf803303cfc0f
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 16230355217
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccbffdf0cbcfdfcf4cfd3ff7cc1fc040c1f3c0030f0c3f30f007c3d
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffcf3f0fccfffccff3ef0cfc3ef3c8c3e3cf80f3
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 17510355217
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc0fcf0ff0ccf80332fc0f80cf30cff4f0fdfc3f4f0f0000c3f03000307f032
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 18790355217
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3cbc323ff7ffd0cc80c133f7f3000c3c30f3c3cfd
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff3303cff3ef0f8f3ef0cfcf3
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 22630355217
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcffcff03ccc3e3cfbc3f3ff40c133f7f3000c3c30f3c0332
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 870371237
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303f0ffc000cfcc00f000c3c300cc3cf0
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8cfd0f300c10f04ffd
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 870371257
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ff00f33cf000c3c30fcc03f0
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8ffd03f4cfd0ff4332
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 870371277
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6aafcbd512aa680797c806aa000d5101aa80797a806ab97e5ea01aa8f2f544000038e749009b8f2f890026efcbe241b26800018000000000602aa68000180026e000e2400003e39d24
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35550003cb55364000f2d400000032016c9afcbe59000065f97e80000fcbc806aa68f2f9646c9a3cbe592aa68003964aa9b97e5f21b26e5f97c86c9a000e592aa6bf2f964
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865761134536) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x65e4382d5540001a38004e5f1cdd0034fcbf3540048071cdd00000190e094d93f2fcb59364fcbf2d64d90f2fcb5d5543cbf2d54d90f2fcb5d554fcbf2d400d0f2fcd5
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc874830000f21d20c00d0071ae6536597e5afa4d965f96be003597c6b994d900796be936401e5af8004e5e4b9e93640001a380048064b9ed55401e5afb55565f96be
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432640030350) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532151671989) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32fc8079cbe201c5f978f2fcbc801900018000), (unpackWindows 9 3 5 0x1a06ab26c94d9364daa9baaa80048000), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865761134536) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432640030350) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532151671989) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 870371337
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8cfd3ff4c3e0f33cf0ffc033000c3c30fcc00c1
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 870371357
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e00c8cfd3ff43320c07ff00f33f3000c3c30f3c00c1
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 870371377
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc33233f4ffd30fbff00f33f3000c3c30f3c00c1
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 870371437
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33230f8f3ef3f4ffdfff00c133f7ffd
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 870371457
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc33233f4ffd30fbff00ff3f3000c3c30f3c00c1
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 870371537
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3ff43c133f43320ff03f0ffc3f3000c3c30f3c00c1
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 870371557
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8cfd3ff4c3e0307ff00ff3f3000c3c30f3c03c1
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 870371577
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30fc8c3e33f4ffd0cc8f3e
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 870379217
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc83fd3ff4c3e0f07ff00307f3000c3c30f3c0cfd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 870387237
noncomputable def c1666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c0f0f0fc3c3c0cc
noncomputable def c1666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8f3fdc030433fdccff7f3fd
noncomputable def c1666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1666tll c1666tlr
noncomputable def c1666trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffe33ffbcffe0fff80ffecccf8f33efccfb0ffe
noncomputable def c1666trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3ffff80cf3c33cfccf3
noncomputable def c1666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c1666trl c1666trr
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1666t⟩
theorem c1666tll_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tll.values = true := by
  decide +kernel
theorem c1666tlr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tlr.values = true := by
  decide +kernel
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1666tll c1666tlr (by decide +kernel) c1666tll_closed c1666tlr_closed
theorem c1666trl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666trl.values = true := by
  decide +kernel
theorem c1666trr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666trr.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c1666trl c1666trr (by decide +kernel) c1666trl_closed c1666trr_closed
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 870387337
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3e0ff833233f4ffd30f8fcc0c30cccf3c0030f0c3f30ffc00c1
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 870387357
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dff300c1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff80fe33f8ffe30f833203c8cfd0cf4f3d3ff4f3e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 870387377
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccf033f0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3fe3cf8cfe3ff83f230f8ffd33f43fd0cc833e
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 870387437
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe03ccf3e0ff8ffefff433233f7cfd3ff4c3e
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 870387457
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff040c1f307c013ff3ffcfc04cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccffefffbcfefcf8cfe0ffbc3e0cc8c3e3ff7f3d33f7cfdfff4f3e
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 870387537
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc0cfc0ff3cf000c3c30fcc03f0
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e0ff83320f04cfd3ff4c3e
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 870387557
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe0fc8c3e0ff4ffd0cc8f3e
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 870387577
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cf83fe0cc8cfd3ff4c3e3ff3ff033f3f3000c3c30f3c00c1
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 5990395217
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c000f000cc0cf30033c303200cc800c1000c0f0f00cff4333e
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 8550395217
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3cf30f8ffd0cc8f3e0307cf0ffc033000c3c30fcc0cfd
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 9830395217
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf80f30cc8ffd00c8c3e0307ff00c07f3000c3c30f3c0cfd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11110395217
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30f3cc3e3ff43323cfbff00307f3000c3c30f3c0cfd
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 12390395217
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33303ccc3e33c8ff23cf8ffd0304cfdf3c0030f0c3f30ffc0332
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 16230395217
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30ffcc3e3ff43323cfbff00307f3000c3c30f3c0cfd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 18790395217
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0fff3c3fc0cf3fc0fff0ff0ccfbf03200cc800c1000c0f0f00cff7f033
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 21350395217
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf80f30cc8cfd3ff4c3e03043f0ffc3f3000c3c30f3c03c1
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 22630395217
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3ff30f8ffd0cc8f3e0f07ff00307f3000c3c30f3c0cfd
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 873443217
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf80c100c3c01fc07cc1
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 3436691217
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d0334f3000c0c300cc00c1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333cc3e0ccbf32f3c8f3e
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 3436771217
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff703dccf70fd3fc00c100c0cf00fc03c1
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf3e03ccccff3cbff2f0c8332fcc8c3e
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
