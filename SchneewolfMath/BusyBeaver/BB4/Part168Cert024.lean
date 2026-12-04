import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1589M : Machine 4 := unpackMachine4 1032701437
noncomputable def c1589tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7dc62c8b02df601c62c0b7d806c8b02df638b22c0b7db22c8b0516e0003690b7d80038b000000000600b7d80001802a8a0026e7337d80038b0
noncomputable def c1589tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337dc6318b0000a3656f30b7db2318b0cdf6c8c62c0b7dc6318b0cdf716462c0b7d8e318b02df636462c337d8d918b02df716462c337d8e318b0
noncomputable def c1589tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538382428336) c1589tlll c1589tllr
noncomputable def c1589tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bb22cdd42e6ec8b375005bc58cdd4016e38b3750b9b8e2cdd4016e01b3750b9b806cdd4000ac656f30002c595bcc01731656f3005b8d8cdd4
noncomputable def c1589tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318e715000ac63b2a40550d8c71500011631c54055458c7150000c638a0400031ce2812e6f18b375005500002810000000ca040000d8c715
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24635428308) c1589tlrl c1589tlrr
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24844524492) c1589tll c1589tlr
noncomputable def c1589trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c58c765016e000d9b4002c62c65d2a8b18b197405cc62c65d017238b1974002b22c65d2a8a01b19740028e2c65d2a8a38b1974aa2b22c65d
noncomputable def c1589trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb9b8e3166d016ec8c59b545bc59166d016e38c59b545b8e3166d016e36459b545b8d9166d016e01c59b545b807166d2e6e01c59b405bc59166d
noncomputable def c1589trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1398951392877) c1589trll c1589trlr
noncomputable def c1589trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cc58c9ba000ac63a6e80028d8c9ba017236326e8002c58c9ba2e6f18c59b4aa280003822e6ec8c59b405bc63166d516f18c59b4002800050e
noncomputable def c1589trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1671632aec059c62cab32e6718b2acc0598d8cabb2e6638b2acc059b22cab3016601b2accb99806cab3016638b2accb99b22cab3
noncomputable def c1589trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1396803896451) c1589trrl c1589trrr
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1399004010093) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671532637) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118c59188e318b223644038b18e8c58c8b0716458c1b1801b00018000), (unpackWindows 8 3 5 0x1725cdd45b80b7015455140028000), c1589t⟩
theorem c1589tlll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlll.values = true := by
  decide +kernel
theorem c1589tllr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tllr.values = true := by
  decide +kernel
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538382428336) c1589tlll c1589tllr (by decide +kernel) c1589tlll_closed c1589tllr_closed
theorem c1589tlrl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlrl.values = true := by
  decide +kernel
theorem c1589tlrr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlrr.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24635428308) c1589tlrl c1589tlrr (by decide +kernel) c1589tlrl_closed c1589tlrr_closed
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24844524492) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trll.values = true := by
  decide +kernel
theorem c1589trlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trlr.values = true := by
  decide +kernel
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1398951392877) c1589trll c1589trlr (by decide +kernel) c1589trll_closed c1589trlr_closed
theorem c1589trrl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trrl.values = true := by
  decide +kernel
theorem c1589trrr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trrr.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1396803896451) c1589trrl c1589trrr (by decide +kernel) c1589trrl_closed c1589trrr_closed
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1399004010093) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671532637) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 1032709437
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c3c30f0f3cfc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf0efc3830ef334c32303b30e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 1032773437
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc323038cfdc0c40f1c3c7cfd
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1032781437
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3fc7ff10fc4cf1f3c73f103c7cfcc0c7c3c00c3c3033f30f1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 1032781457
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f7c3d3fc43f1cfc7ff133c40f1c3c7cfc00c0cfcc0c7cf1
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc33f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 1032653537
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc3ff000f03f000c00f0c3c33f0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f37ff10fc73f13fc700d
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cceff34c32303bcce
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 1032661537
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c03f0cfc3ff0
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc70313ff3ffc00c40f1
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1595tll c1595tlr
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338fcd0f373cd0337ff1003700dc337fcd
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 1032669537
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f13ff3ffc00c70f1
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bfcd00c8c320f373cdc0340cdc334fcd
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1032693537
noncomputable def c1597tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaa6ecca82aaa0026e72aaa8009b9c2aaa9bb32a0055013789400000000600000473218000012cc8600aa28009b9c
noncomputable def c1597tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cb32ca8000b1ccb2a0aaac732ca8aaab1ccb2a0aaab332ca82aaa9bc72a2aaaa6f1ca8000acccb2a2aaab332ca8
noncomputable def c1597tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711924904) c1597tlll c1597tllr
noncomputable def c1597tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000281aaaa006b2e005501378d4555404de352aaaeb32ca8aaab2ccb2a0002eb32ca82aabaccb2a0aaa801acb8
noncomputable def c1597tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55557666b25555013764501557666b255570000d250001990ca040005e39915000199664555550137ab1
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1597tlrl c1597tlrr
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733041863848) c1597tll c1597tlr
noncomputable def c1597trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15555e39955015576665555555d99955015578e65540550359ac9555578e6b240556659ac955559966b255550359ac9
noncomputable def c1597trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c73250eaaaa0000e08002800050e000accc94395550000ae955559966554055035995555540d66554aa28000382
noncomputable def c1597trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924335445) c1597trll c1597trlr
noncomputable def c1597trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaac732566aaaa9bc5598aaab332566aaaaccc959aaaaa6ec566000bacc943aaaa800975e2aaa9bb1598aaaa6f1566
noncomputable def c1597trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x554e000120eaaa801a566514e000120eaaaeb325662aab2cc959aaaacb325662aabacc9598aaa801a566
noncomputable def c1597trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932060923238) c1597trrl c1597trrr
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749937934) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915816137) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xd0359ccb378e6ecc8137d6652cca39933324de29bb00048000), (unpackWindows 7 3 5 0x15554aaaaaaa015455140028000), c1597t⟩
theorem c1597tlll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlll.values = true := by
  decide +kernel
theorem c1597tllr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tllr.values = true := by
  decide +kernel
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711924904) c1597tlll c1597tllr (by decide +kernel) c1597tlll_closed c1597tllr_closed
theorem c1597tlrl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlrl.values = true := by
  decide +kernel
theorem c1597tlrr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlrr.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1597tlrl c1597tlrr (by decide +kernel) c1597tlrl_closed c1597tlrr_closed
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733041863848) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trll.values = true := by
  decide +kernel
theorem c1597trlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trlr.values = true := by
  decide +kernel
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924335445) c1597trll c1597trlr (by decide +kernel) c1597trll_closed c1597trlr_closed
theorem c1597trrl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trrl.values = true := by
  decide +kernel
theorem c1597trrr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trrr.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932060923238) c1597trrl c1597trrr (by decide +kernel) c1597trrl_closed c1597trrr_closed
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749937934) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915816137) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 1032709537
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc3fc3ff000c03f0cfc0cfc
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dc3343cdcfc4ff103c70f10fc7ff1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32303830e0ccb332ff34c32f0c8f32
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 1032717537
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x41232810001778ca0405500002812a8a0026670002a66faa80000000ca0405501337940001765de5000032ef18000000000600000560918000018bbc6000004317794
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e2ecbab000b5862eac0003eb0483000b8bbd4394538000483000acbb2eac002800050e000b5825438055431763d0154fac30940555d9763d2a8a0000e08002b2ef50e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81745941) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b0c4317bb2f37d4099beb0c5decbbd337e2ec65d958240048000), (unpackWindows 4 3 5 0x15455140028000), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81745941) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 1032733537
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff4c32303bcce
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 1032741537
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c31fff303130c40f1
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdc0f4c3df0f4cfd
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cce30cbc32303bcce
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 1032749537
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c70f1fff33fc3ff3031f3f3ff033f33f000c03f03fc03fc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce3338c32303bcce3ff43fdcff703d3fc7ff1c3f7ffd
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 1032773537
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfc3fc3ff00fc003033c3cf0cfc3cfc
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fdc0f73f13fc7ff1c3f7ffd
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 1032781537
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c03f0cfc3ff0
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f13ff3ffcc0c70f1
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1604tll c1604tlr
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce303bc0ef33bffdcff4ffdc3f4ff1ffc703d0ff4c32
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 1032797537
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103fc4cffc30ff00ffc300c430fccc3f03ff0000c00ff0cffc003fc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f33c0cc33f303fcc300e0cf38cffd30ff40ffdcc0c83fce
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 1032653557
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333038ccecf3700d0f34c320fc40f1c3c4cfc00c00fcc0c73f1
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 1032661557
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0cf3cd03343cd30c80f1c3c403100c0cfcc0c400d
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 1032669557
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cfcc0c70fc00c00fc33f00f1
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccce033b0cef33803230c8fcd0f373cdff34c0e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 1032693557
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2daaeaa82aa36abaaa0aa8baaeaa88aa299baaa0002baaeaa88aa2eabaaa22a8800999c000a99baaa0aa2800999c000000006000003aae1802aa20026670aa8a66eaa8
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15154dd58b9015557562e551501338b900015755c555160000b25015537562e400055c3281015404cdc5405500002812aa2005aac22a88016ab00000000ca040004dd5715
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381788670632) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa280003828aa20000e0951502d574554555755d1405502d5745545400023640554dd574554553755d14055013374501540b562e551502d58b9545404cdd1405555d5745
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14538000483544e000120caa880165562aa36ab955a2a8daae5568aa2005955a2a8a66e5562aa2eab955a2a8800964e000aeab9438002daae50e2aa299b955a2a8baae556
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448836159673) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), (unpackWindows 7 3 5 0x11544aa8aa2a015455140028000), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381788670632) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448836159673) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 1032709557
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ffcc0c40f10ff33fc00c0cfcf3f0ffc
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f3700dcfc4ff1ffc70cd
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303830ecc38f32f0c8332cccbf32
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce333bcce3f3bc33
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 1032717557
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15899c2d540564e16b5500010abca040005aaf281015404ce054aa2800999c01540000a0400042d5794000000006000004e1579400016b55e500000003281
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c2d6ab3000b6b5aacd4538000483000a99c2aac002ce16ab3000b38558f8002c2d563e01596b5ad54aa28000382000a0001438002dad563e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23155534677) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b42d69c2d6b5616ace15026699c00048000), (unpackWindows 4 3 5 0x15455140028000), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23155534677) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 1032733557
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3fd30c8c0e03c70f100c0cfcc0c43fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 1032741557
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cfcf3f3c31
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32303bffd0ff73fd3ff4c32
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 1032749557
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc33cff4c32303b0f1c0f703100c0cfc03c43fd
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1032773557
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfc3fc3ff00fc003033c3cf0cfc3cfc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce30c8c0ef338ffd0ff73fdc0f73f13fc7ff1c3f7ffd
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1032781557
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1f3c43f13fc40f1c3c7cfc00c0cfcc0c4cf1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f38c323038ffd0ff73fdfff7c0e
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 1032797557
noncomputable def c1617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff0cffc0fff330fc000c00ff00c3f00ffc
noncomputable def c1617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff73ff1003c40ff10ffc4c0fd
noncomputable def c1617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1617tll c1617tlr
noncomputable def c1617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3b303203ff4cffdf3ff4300e
noncomputable def c1617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcc3ff3cffccf3f33c0cc33f3ccfcc0ff3
noncomputable def c1617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c1617trl c1617trr
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c1617t⟩
theorem c1617tll_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tll.values = true := by
  decide +kernel
theorem c1617tlr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tlr.values = true := by
  decide +kernel
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1617tll c1617tlr (by decide +kernel) c1617tll_closed c1617tlr_closed
theorem c1617trl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trl.values = true := by
  decide +kernel
theorem c1617trr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trr.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c1617trl c1617trr (by decide +kernel) c1617trl_closed c1617trr_closed
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 1032661577
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e0334c320f380f1c3c403100c0cfcc0c400d
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 1032669577
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cef0ccc0e30c800e0f380f1c3c403100c0cfcc0c40cd
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 1032693577
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c7c0f1003c4c0f1033c430fccc3f0c330000c00330f0cc0c031
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ce3c0cc03ce3cc3bf30e30f38300ecc03b00cdff3c400cdcc0c8330e
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 1032733577
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4cfc00c0c3030f3031
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3cecf380cec3f4c32303b0ce
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 1032741577
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f703100c0cfcf3f3c31
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff383ce30cbc32303b3ce
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 1032749577
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cef0ccc3230383ce03c70f100c0cfcc0c40fd
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 1032781577
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f3c43f1cfc40f1c3c7cfc00c0cfcc0c4cf1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc330f3b3ce3f3bc0e3338c3203f70fd303bcce
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 15112645597
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0ef0cc3ff03c70f100c0cfcc0c4c32
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 18952645597
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfff0fccff0ffcc0ec3c4c32c0c403033f3cfc03c7c33
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 1096653537
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c43fcc0f00fcc3f33fc
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f3700dcfc4ff1ffc70cd
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38cceff34c32303bcce
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 1096653597
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fcc0c40fc00c003cc0f30fc
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337ff10fc73f13fc700d
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce333bcce3f38c32cf34fcdff34c0e
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 21576677217
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc700dc3373f103c70f10fc4ff1
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3038ccef33bfcd0f373cd3f34c32
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f00cfc3300fc0ff
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 1096693237
noncomputable def c1630tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa9a006b2a005501367542aabacc32a2aaaeb30ca82a9a006b2a0aaac330ca8aaab0cc32a00550136714000000006000004330180000b0cc32a0002eb30ca8
noncomputable def c1630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14d50000d2501540d660d4aa28009b1d2aaa0026c76aaa8009b1d0000000ca0400066032812a9c0026762aa700099d801540000a040006619815
noncomputable def c1630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927296852) c1630tll c1630tlr
noncomputable def c1630trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaaa0000e08002800050e555598661555550000ae92a8a0000e080550359ac155540d66b040556619ac1015404cdae555501336b955559866b040556619855
noncomputable def c1630trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14538000483554e000120eaaaeb305662aaa006959aaaa801a5662aab0cc159aaaac330566000bacc1438aa6800954eaa9a0025538aaaeb30566
noncomputable def c1630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741541134) c1630trl c1630trr
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465929537589) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x681ace619d6610cc00048000), (unpackWindows 9 3 5 0x55552aab5534aa6aaaa015455140028000), c1630t⟩
theorem c1630tll_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tll.values = true := by
  decide +kernel
theorem c1630tlr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tlr.values = true := by
  decide +kernel
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927296852) c1630tll c1630tlr (by decide +kernel) c1630tll_closed c1630tlr_closed
theorem c1630trl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630trl.values = true := by
  decide +kernel
theorem c1630trr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630trr.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741541134) c1630trl c1630trr (by decide +kernel) c1630trl_closed c1630trr_closed
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465929537589) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 1096693257
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd30c8c0ec0c40f100c030ccc330f1
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 1096693297
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d404d9d30aa6801acf02aa7acc32a26a9eb30ca8015404d9d30aa9c330ca89aa70cc32a00550136714000000006000004330180000b0cc32a0002eb30ca8
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15350359835015404d5ae66a98009b1d53780003494055035983500019866054aa28009b1d01540000a0400000032810001980ca04aa98009b1d
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656034729200) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb0cc1438002eb3050e2a8a0000e0a6a98000382000a0001438055661984d54d5986613405503599c10155986670553566199c154d40d6670553500009e9
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa70009adb9a9c0026b6e6a9801a566514e000120d53380004832aa7acc159a6a9eb305669a9a0027958aa9c3305669aa70cc1598aa9801a566
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731889311318) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457337358009) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x681ace619d6610cc00048000), (unpackWindows 9 3 5 0x4d532aa73534aa6aa6a015455140028000), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656034729200) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731889311318) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457337358009) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 1096693357
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04002d6b676401540000a0405556b674c0000000060000059d0180015404d9c50002a6b6764
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa75ad6cd4aa9a6b5b3501729ad6cd4002d6ceca900015b3a054aa28009b1d000a9b3b2a405c8135b35
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60830337) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa75ad9ae8aa9a6b66ba01729ad9ae8002d9d050e01555b3a704aa28000382000a000143805c81366ba
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e5b5ad6b6cb96a6b5adb54db5ad6b6cb968135adb514e000120cb968009adb54da04d6b6d536a6b5adb
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24921204410) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24921201461) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5b26b6026d5ad535a8135b3a15b380048000), (unpackWindows 6 3 5 0x5c9553015455140028000), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60830337) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24921204410) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24921201461) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 1096693377
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccd033c4ccf10c334c031003c4030c000c0033030c30c0f1
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccf3330cc3b330e3c0cf3c320c0380c32cf33730320f0cb300e
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 1096693437
noncomputable def c1635tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaabacc32a0002eb30ca82aabacc32a0aaac330ca8aaaaccc32a0002c330ca8aaab0cc32a0002b330ca82aaa99b32a2aaaa66cca8015404d9e5000000001800000ccc06000004330180000a99b32a0aaab330ca8
noncomputable def c1635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15404cd8f55550000d25555404ceac4aaa8009b1d00019866054aa28009b1daaaa0026c74000660328101540000a0400000032812a9e0026762aaa801aca8015404d9f5155501367d4aa9e00267600004d99815
noncomputable def c1635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963122344) c1635tll c1635tlr
noncomputable def c1635trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001438aa28000382aaaa0000e09555035985555559866154055035985555540002ba55554d9985555540d66b040554d9985555559866b040554d99ac155553666b040556619ac101540d66b040556619855
noncomputable def c1635trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15538000483aaaa00695994538000483aaabacc159aaaac3305662aabacc1598aaa801a566aaaaccc159aaaaa66c5662aaaccc159aaaa800954e000b0cc1438002eb3050e2aaa99b1598aaac330566
noncomputable def c1635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724763918) c1635trl c1635trr
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927284285) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x681ace6199b3204cf5984330666099b00048000), (unpackWindows 7 3 5 0x15554aaaaaaa015455140028000), c1635t⟩
theorem c1635tll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tll.values = true := by
  decide +kernel
theorem c1635tlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlr.values = true := by
  decide +kernel
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963122344) c1635tll c1635tlr (by decide +kernel) c1635tll_closed c1635tlr_closed
theorem c1635trl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trl.values = true := by
  decide +kernel
theorem c1635trr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trr.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724763918) c1635trl c1635trr (by decide +kernel) c1635trl_closed c1635trr_closed
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927284285) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 1096693457
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc0ef03bccdf3c4ccd30cb0f1c0c40f13cf00300cf333cfcf0cf1
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1096693497
noncomputable def c1637tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9aa7acc32a0002eb30ca82aa7acc32a0aa9c330ca89aa6ccc32a0002c330ca89aa70cc32a0002b330ca82aa69ab32a26a9a6acca8015404d9e5000000001800000ccc06000004330180000a9ab32a0aa9b330ca8
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1555666704055013563d54d404d58f553e0000d252aa60026c766a98009b1d54d404d66c400066198150001980ca04000559981501540000a0553501367cc2aa6006b3c26a9801acf00000000ca04aa28009b1d
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818285516) c1637tll c1637tlr
noncomputable def c1637trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb0cc1438002800050e000accc1438aa2800038254d40d6613553500009e99aa60000e09535661984d54d55666134055661984d54d40d6670405566199c154d5986670405503599c101555666134055035984d
noncomputable def c1637trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26a78009adb54ce000120caa78009adb9aa6006959a6a9eb305662aa6006959945380004839aa70cc159a6a9b3305662aa70cc159a6a9a6ac5669aa60027958aa9a6ac5662aa6ccc1598aa9eb30566
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783484174) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457425848769) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x681ace619ab3204d7598433066609ab00048000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1637t⟩
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  decide +kernel
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818285516) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783484174) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457425848769) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1096693557
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0c031000c0033c30cf000f1
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30ecc0c8300eff3c430cdcc337300e
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1096701217
noncomputable def c1639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118c9854000464c615015404c9854000498c2810000000060005500002810000000ca04000464c281
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa98c9954002ca3193d000b19464f4002a63193d2a8a0026474002a64caa9016a04c64f4002c63193d
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77800981) c1639tll c1639tlr
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15f194632c057c6318cb015f28c632c05781318cb015f28ca2ccb5780098cb015e98c632c057a6328b3000b28c9ec94538000483000a98c9ec8002800050e000b1931ec805a81327b2000b18c9ec8057c6328b3
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x946518c931901328ca328c6318a631026319300048000), (unpackWindows 5 3 5 0xb5015455140028000), c1639t⟩
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tll.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlr.values = true := by
  decide +kernel
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77800981) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 1096709217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30ec3c4ccd00c303103c4c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 2376717217
noncomputable def c1641tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc303f0333c00cf0c33c3ccf0303c000f0c03c3cc30000c3c030f0cc3c0f0
noncomputable def c1641tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf1f33c7f0f1f03c4f0f1033c7c331003c7cc31f00c4cc3130cc4c0f1
noncomputable def c1641tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1641tlll c1641tllr
noncomputable def c1641tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00df0034cff1fcfc40ff1f3fc433f1ccfc4c3f1ff3c403f1f0fc4f3f1
noncomputable def c1641tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccdf3337f0cdcc334f0cd03334c0cdf0337c30df3034c30d0033430cd
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1641tlrl c1641tlrr
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1641tll c1641tlr
noncomputable def c1641trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0383c0e0c03b30f2cf3cb300ecf0cb33cdcc0cbfccdcf334fccd0cf373332
noncomputable def c1641trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcce0cf3b3ccefc3383cce3f33830cecc33b330eff038330efcc38f0ce
noncomputable def c1641trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1641trll c1641trlr
noncomputable def c1641trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc3333ff0cc0333ccccc3c33cf0ccf0330c0cf3033fc0ccfc33
noncomputable def c1641trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0ff3c3ff30fccc3cf30f03c3cc30ff0c3cfc0f3f3ccf00f00c3c330f
noncomputable def c1641trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1641trrl c1641trrr
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1641t⟩
theorem c1641tlll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlll.values = true := by
  decide +kernel
theorem c1641tllr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tllr.values = true := by
  decide +kernel
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1641tlll c1641tllr (by decide +kernel) c1641tlll_closed c1641tllr_closed
theorem c1641tlrl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlrl.values = true := by
  decide +kernel
theorem c1641tlrr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlrr.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1641tlrl c1641tlrr (by decide +kernel) c1641tlrl_closed c1641tlrr_closed
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trll.values = true := by
  decide +kernel
theorem c1641trlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trlr.values = true := by
  decide +kernel
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1641trll c1641trlr (by decide +kernel) c1641trll_closed c1641trlr_closed
theorem c1641trrl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trrl.values = true := by
  decide +kernel
theorem c1641trrr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trrr.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1641trrl c1641trrr (by decide +kernel) c1641trrl_closed c1641trrr_closed
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
