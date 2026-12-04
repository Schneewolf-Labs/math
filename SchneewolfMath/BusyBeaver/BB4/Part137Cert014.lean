import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c583M : Machine 4 := unpackMachine4 6159035217
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x61200026390c523273c00098dc290189cf00026370a400000000000c40101848c0000098e012320300000263800000006d5a431004c9cf280000263808123270098d16d6000189c026345b581cf2a045b5698d2000000000000030000000045b5690c0000073c000025b287cf2a045b5698d2189cf28000026380
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x2048c9c02637163e1cf7cf5698e47ca9f3df3d5a6391f2a0000076d5a433c4800073d16d5a4a0e0000070000033c4800073d5a6391f2a0000005690c41c0800006098d16d59d0000000000c41c08f7cf29b5698e48100000700025b54f401cf29b5698e4812a048c26345b567400073c000000a0e
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2326329109872436273) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x3273ca000000809cc80c800000009030000000096d5607e73ca800000009033df3df6d5a633e4801cf28000000903612320000000240c00189c00098cf927cf7cf45b5692a3a048c9c00098cf920189cf0000092a3800006002639274a2a048c0098e49e0923273c000024a8e1cf7cf45b5692a3801cf7db5698cf92
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xf7cf2a345b560a7812320000009323c01cf2a345b560a748c9d600026345cc001848000024c6f3ca8120098d131bc06275800098d1737cf2a026345b495c00006000096d2571cf2a026345b495cf2a04a345b5693301848c000000809d2320300000020272a048c000263811c000002345b56963
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1773558984846876711) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 432933344581182) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x45b5696d5a6300026326345b00025b8d16d50098d10000096d5a43000003000000), (unpackWindows 24 4 6 0x6278123278123207cf2a01cf2a03df3df0073df0000183ca8120006120189cf48c9cf7cf7cf1cf7cf0001cf48c80c2a048c01848c6273ca3273ca3df3ca0073ca000007000000), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 3) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 3) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 3) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2326329109872436273) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 3) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 3) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 3) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1773558984846876711) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 3) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 432933344581182) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 8719035217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff40cc10cff4fff0000c00f303c3c000c1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fc3f3f3fccff0e0c3c83cf23c03bc033
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 9999035217
noncomputable def c585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0103043013007c013c043f03fc0cf000c00f0f3c3ff0
noncomputable def c585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233c833230cbc323cc8ffdfff7f3d0cf4f3d0ff4032
noncomputable def c585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c585tll c585tlr
noncomputable def c585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333303cf033ff380330ccfc0efc3800e3fcbff2303bcce
noncomputable def c585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33f00f0fcf3f3cc3cccf
noncomputable def c585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c585trl c585trr
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tll_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tll.values = true := by
  decide +kernel
theorem c585tlr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tlr.values = true := by
  decide +kernel
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c585tll c585tlr (by decide +kernel) c585tll_closed c585tlr_closed
theorem c585trl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trl.values = true := by
  decide +kernel
theorem c585trr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585trr.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c585trl c585trr (by decide +kernel) c585trl_closed c585trr_closed
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 11279035217
noncomputable def c586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc00c10f043f000c0cf0f3c0ff0
noncomputable def c586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c8332fff4c32f0c8f32
noncomputable def c586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586tll c586tlr
noncomputable def c586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33bfcec0ccf0effcbc0e0c3bf0e
noncomputable def c586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf0fcf3f3c03c3cf
noncomputable def c586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c586trl c586trr
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tll_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tll.values = true := by
  decide +kernel
theorem c586tlr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tlr.values = true := by
  decide +kernel
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586tll c586tlr (by decide +kernel) c586tll_closed c586tlr_closed
theorem c586trl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trl.values = true := by
  decide +kernel
theorem c586trr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586trr.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c586trl c586trr (by decide +kernel) c586trl_closed c586trr_closed
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 16399035217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0c3c8f00ef00cc33fd000c0f0f0003040332
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21519035217
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc830f20cff43ffd00cc8fff000304f3f0000c0f0f003fc00fc1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3fffc03ff03ffc3ff3cf38ffce0ffc8f00e3c33bc033
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 22799035217
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307ff003043f000c0cf0f3c0ff0
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbffd0cc83fd0f04fc1ff04ffd
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcec0cff0ef03830e3c3bcce
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff0fcf3f3c0fc3ff
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 24079035217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233cbffd0ccbcf20ff40c10f07cf000c0cf00fc0ffd
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff0fcffcec0cc3ce333bcce3f3b03f
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 2382883257
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd35e0000e08000006438239ce0000e09e7380003826bce0000e080778009a29000e04c69271ab000020100000000601f8d0000b240000000c8040002631a49
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e4002634c00901318d37e340011b68ef500004833bf0002751c003813493e01de04c7118003800379201de000143b1a68000792000098d2478003a6317d2
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73614210) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2631026200240018000), (unpackWindows 10 3 5 0x1f8d1df8d35e03bf1a6b5e779ce739c0038000), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73614210) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 2382883337
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3000c0c300ccccc00f000c30300cc03f0
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfc10ccb3320f073c1c304cc1f304fc1
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33b30e3c3bf0effcbc0e33cbcf23fc830e
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc3cc3f3c0cf33303cf3f3
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 2382883397
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040cc0f300c10fc000c00c033003c030c
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0ef33bfce0c3b30e3fcbff2f038f0e
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc3cc3f30ccf33303cf3f3
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 2382883457
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bf498c69240038131a497ebe04c69240002631a490000000c8040778009a2900000000601fae0000ca4d7320000805fae0011a31
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de04c7518003813493e7ebe04d24fb5f78000d4601de00014380038003792d7de00269a40000064382000118d0e08000263491e
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3229050149449) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bf498d25f9f77c634bea3bf408d3fcaefd0234ff2bbee98c5f49fae00046667ebe0045f48003a6317d23bee98c5f48077c634bea
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fa901318d301e4002634f5f900098d3002404c634cefd0009e473bd4000120fefd0000483d718000224eefd0009e47
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3229050161534) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162383068486) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13188131002200240018000), (unpackWindows 11 3 5 0xfd7dfae5dfa3bf577dcefbebef7dde03bc0038000), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3229050149449) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3229050161534) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162383068486) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 2382883537
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f00fc0ff03f000c00f0c3c33f0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff04332cccb3c13307cc10f04fc1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0c3b30e3c3bff233cbcf23fcbc0e
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfcf00fc33f0f3ff3b03303cc3f3
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2382883597
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c133043fc00c003c03f00c1
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332cf04fc1ff07332
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338f0efc3830e3fcbff2f03b30e
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c3f3c0cc0f3c3cf3f3
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 3662891217
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b7497be924003812fa496ebe04be92400025efa496eb800030940768009a29000000006035cc00001800000000c8075f68009a29
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1baf8134936000e000da4800025f491e000e04d24d8076800050e6eb8000e18400000643820000f7d0e0b5f6800050e
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220459944521) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edd0070ff201daf7d2fa9b76bdf4bea3b7401c3fc8edba5ef6d26dda04bf4f9baf80036c2000e97bdb4aedba5ef6d2
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ba9012f7d301e40025f4f5f900097d3002404bdf4cedd0009e3fbb7497d25f8ed50000483fb54000120eedd0009e3f
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021436709246) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810846014) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25ef025e00240018000), (unpackWindows 11 3 5 0xdd7dbae5dba3b7576dcedbebed6dda03b40038000), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220459944521) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021436709246) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810846014) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 3662931217
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc1ccc000100c30300cc0301
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8032c0c8c320c340cd3f07fc100343cd
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc3bc0e0c3b30ef3c8ff23ccbf3233cbff2
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f03cf0f3ff3b033cccc3f3
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 3663011217
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc10fc33f000c00f0c3c0001
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc3203f43fd3f07fc100f4032
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30ef3c8ff23ccbf3233cbff2
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f3c03f0cf03cf0f3f33bfcec0cc3f3
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 8782955217
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff04ffc13cf04fcc10cf040fc100304f3303fcc00c30000c0f0303f0c0f0c1
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e0fc38330e3c038fc0e3cc383cf20cfc80f320f33403320c3c83ff2
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf300fcfc0f3f3cccc0f3333cfc033f30ccf3ce3c338fcce3ff3bc333
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cff0c3fcf0ff333fc00ff303ccff3f0fcc0ff3f3fcc030f
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 8783035217
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf040cc13f304f3c1003040f303fcc0fc30000c0f0303ccc0f0c1
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30e03c38fc0e0ffc8f00e0cc3830f20f3c803320c3f43cfd03cc833f2
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33cc03f3f03cfcf33303ccccf3f30ccffcef00ccfcce3fc38f0ce3cf3bc333
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fcccff3c3fc0cf00f3fc00ff303ccff3f0fcc0ff3f3fcfc30f
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 15182883257
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdb5e0000e08000006438239ce0000e09e7380003826bce0000e080778009a29000e04c69271bb000020100000000601f8d8000b240000000c8040002631a49
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e4002634c00901318d37e360011b68ef500004833bf0002771c003813493e01de04c7118003800379201de000143b1b68000792000098d2478003a6317d2
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73614210) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2631026200240018000), (unpackWindows 10 3 5 0x1f8d9df8db5e03bf1b6b5e779ce739c0038000), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73614210) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 15182883277
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d9a000038200000190e08e738000382a1ce0000e0b343800038201da00264a4003812f94100000000601b6c8000a240000000c80400025ef941
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2004bdf2ced500004833b6c00272fc07800097cb000e04ca0d8076812fb3e01da00014380038003692000097ca078003a5ef6ca
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955266) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25ef025e00240018000), (unpackWindows 9 3 5 0x36d93b6d6cd0076e687a1ce739c0038000), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955266) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 15182883377
noncomputable def c604tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x1c49b38516ae400950810000da52c39000000308010e34009242900029c32c39652e1d3610c652c4cd610c892c4cd610c64b4000202400000000600648c000202488b40002024892e1d3610c
noncomputable def c604tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x7ee69c35d393ec801991417ee66c35d390e7e9c36d196ae66c35d396ae69c35d393eca9bd910173129bd91013eca6bd9101001e1d374993ec801990a973126bd91010e7e6c36d19
noncomputable def c604tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8719857963137) c604tlll c604tllr
noncomputable def c604tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x1cda53e5a001e6c33e5a00029ba1c1e001c0031a120000d9c1c1e001c492283600021960e0200001840e0200012960e0272d61d3ad5172d44cdad513efc4cdad513efe1d3ad510e34000140e
noncomputable def c604tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6ae69d69cd67ee69d69cd66ae66d69cd60e7ccc87eca0e7dec87eca7ee66d69cd60e7c49b64963ec8010a0b6001e1b64c7e6ae400040667ee400040663ec8010548e7310010a0b6
noncomputable def c604tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8216854106) c604tlrl c604tlrr
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7907036467521) c604tll c604tlr
noncomputable def c604trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x7ee4cc86b126ae5ec86b120e7e1d3650e0e7e9d68cfe0e7c4cd650e6ae4cc86b127ee61d388f67ee44cd88f66ae61d388f63efe1aea8e63efc4a8a8e672d61aea8e66ae44cd88f60e7e6d68cfe
noncomputable def c604trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x7280000120364a8000324373129b0812e73126b0812e3eca9b0812e1a28000120372d69bd73223efe9bd732272d66bd732272d401973223efc01973223efe6bd73223eca6b0812e
noncomputable def c604trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8720373803794) c604trll c604trlr
noncomputable def c604trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x89004cd7ac365021d37ac37f529c3a6bb7f526c3a6bb6b529c3a6bb65004cd7ac36b500099aa37f500099aa33ec8009466f894000032430e50009364b003849b4a736b526c3a6bb
noncomputable def c604trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3f1a1d3875b733a1d3875b3f184cd875b3eca9c3974f73129c3974f73384cd875b73100095b373eca6c3974f003a1d386eb0e9a6c3a6db0e9a9c3a6db3ec80095b3773126c3974f
noncomputable def c604trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9415135820483) c604trrl c604trrr
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6957847032387) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7891006826726) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x874c4cda70e6c3a6f66bd369449b0064009000c000), (unpackWindows 10 2 7 0x7310fbf7ee5ab972d4fb20e7c38d001c000), c604t⟩
theorem c604tlll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlll.values = true := by
  decide +kernel
theorem c604tllr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tllr.values = true := by
  decide +kernel
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8719857963137) c604tlll c604tllr (by decide +kernel) c604tlll_closed c604tllr_closed
theorem c604tlrl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlrl.values = true := by
  decide +kernel
theorem c604tlrr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlrr.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8216854106) c604tlrl c604tlrr (by decide +kernel) c604tlrl_closed c604tlrr_closed
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7907036467521) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trll_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trll.values = true := by
  decide +kernel
theorem c604trlr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trlr.values = true := by
  decide +kernel
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8720373803794) c604trll c604trlr (by decide +kernel) c604trll_closed c604trlr_closed
theorem c604trrl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trrl.values = true := by
  decide +kernel
theorem c604trrr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trrr.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9415135820483) c604trrl c604trrr (by decide +kernel) c604trrl_closed c604trrr_closed
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6957847032387) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7891006826726) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 15182883477
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d9a800038200000190e08e738000382a9ce0000e0b353800038201da00264a4003812f94100000000601b6c8000aa40000000c80400025ef941
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2004bdf2ced500004833b6c00272fc07800097cb000e04ca0d8076812fb3e01da00014380038003692000097ca078003a5ef6ca
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955266) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25ef025e00240018000), (unpackWindows 9 3 5 0x36d93b6d6cd4076e6a7a9ce739c0038000), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955266) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 15182883597
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x463438201de00014380038131a49000098c692400000643827e3a0001b70000000320100000000601f8d8000ba47e3a0001ad00778009a29
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bf00037bdc07900098d3002404c634cefc0017eef000e98c5f48ef50000483000098d2478003813493e01de04c7118efc0009dc7
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538322) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2631026200240018000), (unpackWindows 4 3 5 0x3bf003bc0038000), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538322) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 21582955217
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c103f0400c13c30403c13f3c0f3f0000c0f0f0033c0fff0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0cc383cf20cfc83ff200cc80f323ff0433cd0ff3430f2
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330fcfc033303ccccf33f338f3ce0fc38ff0e3c338ffce
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc0fff33ffc3fff00fc0f3f03fcccff3f3fcfcf3f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 21583035217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f203cc830f20fff40fc10cff403323c304fff000304f3f0000c0f0f003fc033c1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffc0ffff00fc03f303fcfc0fff00ccf3ce3ff380f0e3c038330e3c338c0f3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1166883217
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3033f3cbc0e0cc80300304cf2
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 3790931217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c3c8c3cd03334cccd33f3400c1033043330000c003300fcc0c0cd
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3fcff3f0fccf3f33ffcfc0f33c3ccff0e3c038f30ef00cfccf3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 3791011217
noncomputable def c611tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73cc2e17e1481cf31f85f852073cc45f2e1481cf3217cb852073cc0007e1481cf31f2cb852073cc01f2e1480000000000c0000007e1543001cf30b2cb852073cc25f2e148
noncomputable def c611tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1cf01f85a310073e17e168c4f31200001f250073cb2e168c401cf7cb85a310000215431004000045f8440100002145f8580f312000004010000000031004000025f8551d
noncomputable def c611tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30074724704) c611tlll c611tllr
noncomputable def c611tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf3127cb2cb853cc4807cb2e1400182e145f7500061f8517dd4f3122cb2cb853cc4917e17d14f31285f85f453cc49f2e17d14f31201f85f453cc4897e17d1401d800025f75
noncomputable def c611tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8cf1c00001c08f3127e17cb851c71c00001c08f1c7000007023cc48025f2e14f3128517cb853cc4917cb2e14f31285f2cb853cc48001f2e14f3122e17cb85
noncomputable def c611tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 267259271629701) c611tlrl c611tlrr
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 267259385241413) c611tll c611tlr
noncomputable def c611trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x725f84f120001d17e13c4800070000cf120001e15433c48000701f84f120073c0000303801cf7e154c0e0000000c41c0800005431070200001f8441c08f32300000f12
noncomputable def c611trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x8517581f0073c000974cc01cf2e17cc860073df85f321873cc000009030073c001f321801cf0097cc860001cb85a58f800077e16963e1cf3000048d2801cf8517cc86
noncomputable def c611trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32312413970) c611trll c611trlr
noncomputable def c611trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d625f8516b0075917e145ac01d62cb8516b00759f2e145ac01d601f8516b1cf3217e1495c00072e145d5b1cf3007e1495c73cc25f852571cf3117e1495c00077e145d5b
noncomputable def c611trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf3217e149fc73cc01f8527f1cf3097e149fc73cc45f8527f1cf31f85149fc73cc2cb8527f1cf30000049fc73cc0002527f1cf30b85149fc73cc7cb8527f
noncomputable def c611trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2020882272619) c611trrl c611trrr
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30074689599) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220791383787266) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x85f8517e125f8407e17cb84b2e17e17cb85f8517c025f0007df8557e144b85185f2d17cb25f2c07cb7cb2cb2cb0002615430000c0000), (unpackWindows 9 3 6 0xf3233233c01cf1cf3233c73c71c71c70001c0000), c611t⟩
theorem c611tlll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlll.values = true := by
  decide +kernel
theorem c611tllr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tllr.values = true := by
  decide +kernel
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30074724704) c611tlll c611tllr (by decide +kernel) c611tlll_closed c611tllr_closed
theorem c611tlrl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlrl.values = true := by
  decide +kernel
theorem c611tlrr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlrr.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 267259271629701) c611tlrl c611tlrr (by decide +kernel) c611tlrl_closed c611tlrr_closed
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 267259385241413) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trll.values = true := by
  decide +kernel
theorem c611trlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trlr.values = true := by
  decide +kernel
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32312413970) c611trll c611trlr (by decide +kernel) c611trll_closed c611trlr_closed
theorem c611trrl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trrl.values = true := by
  decide +kernel
theorem c611trrr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trrr.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2020882272619) c611trrl c611trrr (by decide +kernel) c611trrl_closed c611trrr_closed
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30074689599) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220791383787266) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 8910883297
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3fc0333c3cc03f300cc830f2000c00f0c00304f00e
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 8910883337
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc383cf23c038fc0e003040332000c00c3003c3030f2
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff3fccfff30cf3cfcf3f30cfcf333c3cfc3f3
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 8910883397
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033030ccf00e3f038ff0e00cc830f2000c00f0c003043cf2
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ff3f3fccfff33f3cc03f3f3ccc00f33c3cfc3f3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 8910883457
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc33cf3c3cc0f0ef00cc03f30c3c83fc100cc800c1000c00f3c0cf04f00e
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 8910883497
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3830f20f3c8f00e003040cc1000c00f3003cf00332
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf3ffcc33cf03f3fcff33c3cfc3f30cfcc3ff3
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 8910883557
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cfff30cf3fc3f3f00ccf0f3f3fccf00e0c3c83cf203304003003cf000c100cc8ff0e
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 8910883577
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0fc3830f2033c83cf2003040cc1000c00f3003cf00332
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf0ff3c3ff33ffcc33cff0fcccff3f00ccf0f330fcfcff3
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 8910883597
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0330f3c8f00e3fc380332000c00f3c0030430f2
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cfff30cf3c0ff3033cc03f3f0fcfcff3
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 10190931217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc383cf23c038fc0e03c340332000c00c300030430f2
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff3fccfff30cf3cfcf3f30cfcf333c3cfc3f3
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
