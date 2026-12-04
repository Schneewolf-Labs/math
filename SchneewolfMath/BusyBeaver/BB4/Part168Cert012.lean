import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c830M : Machine 4 := unpackMachine4 9351989217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00b3c02003c4003dcc008cc310f0c4c031000c00c300c0c4c331
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cc30f3003c300f3303c300e0f03800c2ccc08f302cc3080303
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 9991989217
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc310f0c4c331300c43031000c00cf0000c40c31
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f008f0020f00b3c0230cf43002000f4c03d330f73002
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b3cc20c0383c0e0c30b30c2ccc08f302003083cc2
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f3303c3c0f00c3c300f00ccc000f3003c0c0f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10631845217
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c000f000083002000c0c031003c73002
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10695845217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003f30020c0380003003c40002000c00031300c43002
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 10951893217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334c0f1033c4c031000c0303000cc000f1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00330003f300e0c00b30020c038330e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 10951973217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f4c031003c40ff10cfc00ff0000c0303000fc03ff0
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003c33ce0ff3800330c00b300203ff4cffd00008300e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 2) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 11271853217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30034c0f100fc4c031000c30030003c000f1
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00330003f300e0c00b30020c03830ce
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 11271869217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8000d3003403cd300c400f1000c000f00c3c003f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f000ccc0330003c00ce0c00b30020c03830ce
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 11271877217
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c7c0f0000c000f0303c00031
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00800020c008c00d0cfc4f3f1fcfc7c00d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c838tll c838tlr
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c300f3c03cc00fc00cc000ff003ff0ce0c338f0ce3c03bf00200038300efc0380033
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 11271893217
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c43330cccc000f00f0c33c30000c03030cc0c00330
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334cc0d30c3400cd333c403f1003c4c0f1033c4c00d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc03b3302cc30b3cc2cc0083c023333400020c00b3c02
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c000f3003ccc0f0c3383ccecf038330eccc380033
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 11271901217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003c403f130034c031000c000f0000c43031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f000cc000f3003c300ecc008f0020003830ce
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 11271909217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00f0c33b30020c03800330000803f130034c031000c000f0003c43002
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 11271949217
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00f0c33b30020c03800330000803f1300f4c031000c000f0003c43002
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 11271973217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff40ff1003c403f1300f40ff00ffc030f0000c000f00cfc0c031
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0cf383fce000cf30020c038000203ff4cffd0c00830ce
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 11271981217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x20c00830f100fc4c03d300c7c031000c000f0000c400f1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c000f3003fc00f3c03830ce3c008000e0c0380033
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 11271989217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33002030080002300f4cc3d0c008c331003c4c031000c000f0330c403f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c3cc00f000cc000f3303c300e0f03830c2cf00b3302cc30830ce
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 11335845217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e000cc000f000083002000c0c031003c73002
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 11399845217
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c003303308300e00ccc3002cc00800f1000c0c0310000800c2
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 11463845217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c03f3000cc00f303fcc3002cc00800f1000c0c03100008300e
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 11911845237
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0000c300c73002
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 11911845257
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0c03800030c00c00f10c0080031000c0000c300c73002
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 11911845277
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c3003003c40002000c0000c300c73002
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 11911845297
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800030c00c00f1000c0000c300c73002
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 11911845337
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0000c300c73002
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 11911845357
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0c03800030c00c00f10c0080031000c0000c300c73002
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 11911845377
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c300e0000c3003003c40002000c0000c300c73002
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 11911845397
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800030c00c00f1000c0000c300c73002
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 11911845457
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0c03c30030c03800030003c00f1cc008c031000c0003c0c0c4f002
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 11911845477
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003c300e0000c3003003c43002000c0003c300c73002
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 11911845497
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0003c300c73002
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 11911845557
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c00f1000c0003c300c73002
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 11911845577
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0800f1cc00b3c02300c4cc31000c00c30000f0c331
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f00c0cc00f3303c3003cc308300e0f0383c03
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 11911845597
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c73002003c4c0f1033c4033c30cf0003c000c00330300f0c031
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30cc00fcc30c0cc30f30f30030030f330ecc038330e0c00c30c3
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 11975893217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c00c000d000c0c031003c73002
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 11975973217
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c403f103fc40ff00ffc030f0000c000f00cfc0c031
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033003c30ce0cf383fce33ff7300200ff4c3fd03ff4300e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 12551845237
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc008300e0c0ccc031000c0000c0033000f1
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 12551845477
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c300e0c0cc00f1000c000fc300c73002
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 12615893217
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003f330e0c0cf30330c03b300e03334cccdcc008330e
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 12615973217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd300c400f103fc40ff0000c003f00cfc03ff0
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce0c0cf300230ff40ffd33ff4300e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 12679853217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x308c023c0830d003700dcc343f103c70f1c0c40300cc00f0ccc73f1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3cf330ccf333003f03333380330338cc23038f0ec338c33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 12679893217
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c03800ce0c0cc000d000c0c031003c73002
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 12679973217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d003c403f103fc40ff00ffc030f0000c000f00cfc0c031
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccc00f0c33833ce0ff3b30020c0380ffd00ff4c3fd33ff400ce
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 14087893217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c43330000c3303000cc33330
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc038330eccc3b3002303340ccd33334300e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14471909217
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc33f30cc3c33cf00ccc33330000c33030cf0c03f30
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd303340ccd33334cf31300c4cc3130cc400f1
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc20fc0b3f02cc3083302cc00b3c0200c0b3302
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030fccc3f30cfc0c03cff08300e0f038c03f
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
