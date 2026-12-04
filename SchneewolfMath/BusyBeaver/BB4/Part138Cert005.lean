import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c291M : Machine 4 := unpackMachine4 18027843457
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f304c320cc80c1c30703c00c30303004cc1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3ffcfbc03330c33eccf803e33cbcf2c0f8f3e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 23147843457
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb33233040c1c30703c00c30303007cc1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00ccfef3f8cc33cf833eccfb03ef3c803ef0fbf3e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 111043457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cc1f30433230040c100c3030c0f30c1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33efcc803ec0f8f3e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 120643457
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf30cc33e0c30cc03ecf304033200cf80cc10c30730c1cc0040030300f0c33c003043cc1
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1403843457
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3cff0300f3ccf0000c3c030f03c3c3f0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0733c13cf04f0c1cc00400c1cc3073cc1
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8c33e0ccf803f200cc830f20f3c8c03e
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cff0f0c33cf00f033f830c30f30cf30f
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 3963843457
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c830c1cc3073001000c0c030300f000c1
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c8f0f2fc3c830f200cc8c0f2f03cb30f2
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c296tll c296tlr
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3c330f3cc3cf00f0c30f300ffc03fc33e00cf8c33e300fb3cf23f3cbfcf2f00fb3003
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 5243843457
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3323ccbf3203070c100c303c3004332
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f330fcc3303f03e33cbcf200fb003
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 7803843457
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33001330f0033c0c004303c000c0003c300f00c3c
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc800c10c30433010f0073c013f0073301
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f8303e030f8003e0c3c80cf200fc8c03e
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cfc0f0cc3cf00f003f830c30c03c3c0f
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 10363843457
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2000f830f200cc800f2033cb3c01ccc04cc3c000c0c03ccc00400c1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c30cf3c03c3c0f3f03c00fe0c30ccc3e0c0f80c3e00cf8300f
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 11643843457
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf00f0000c30c30003c03320c3cb3001000c0c03c00304c03e
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 16763843457
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c803323c307f0c1cf307300100304c03c000c3c03030cf330c1
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33efccf8f03e30cf8333e00fc80ff2fc3c83cf2ff3c8c03e
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff8fffe3cffbf3fe03ffbfcfe00ff83cfe3c3f80cfe3f3f833fe
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffff33f0c3fc3cff3c0fff03ffc00c30c30f30cf33f
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3300), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 18043843457
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f200cc830f2fc30730c13c3073cc1cc004c33cf0cf0c03c000c3c030f00f000c1
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f83cfe3ccfbc33e0ccfbf33ef00f80ff2300fbfcf20f3c8fcf200fc8c33e
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03f0f30ffcc30c30ffffefc00ff0c30fffbf3fe03ff833feff3f803fe3cff8fffe
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3f3fff0ff0f3fc30ff3ccfff33f3c3fffcff
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 23163843457
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3c0fc33ff03ff830fe00ff830c303fc803320c3cb3001000c0c03c00304c03e
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 127043457
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330f03efcc803e030f332c304332300403000f303c0304f32
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 69443477
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f07cc103070c133043c1
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c305tll c305tlr
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0fc033338fce330cf0e0c3b30efcc8332ccc8f32303bf0e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 72643477
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc130c80c100c3030c0f30c1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc3bc03330f30e3ccbf320c38f0e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2635843477
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30703c00c3030c004cc1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303ff0ef00ccc30c3b30efcc80f2c3c8f0e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 15435843477
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323cc8c32f3070320cc80c1c30703c00c3030f004cc1
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330ffc03fc38c03330c30ecc38c0e03cb0f2f038f0e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 79043477
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cc1f304c32c0f00c100c303000f30c1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc33c3bf0efcc830ecc3bc03
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 85443477
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c1330f3cc3c00307c03c000c3c030300f00c3c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30cf0030c30c330e00cc83332ccccb330e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 88659477
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf4d5f504003bf54d41000efd5f5040780f5462d00017d508060b38003d213c2601bf504000000320101e1abeaf4213800037e801e037eaf40000000018059d00000600078000058c01e1aa6af400005354201
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf09807a863000f4d5204c003df54813000e000e04c0780dfaa4e82ce000100c003bf548130001abea878f05807aa1e0001aa6a87800000643823c1801eb144f0580003820001aa10e080780f589b2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039498561) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6afad53437e803d5f57a6aefd5efaa53547ea801bc0018000), (unpackWindows 6 3 5 0xf0980f03c17059c0038000), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039498561) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 88667477
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d3c3040c0dc303400c1000c3c030300f300c1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30cf0030c30c330e00ccb033230ccb330e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 88675477
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8cc0dcc0c80c0dc0f04c00dc3034f0c10030700c1300f00030f00c000f0303f003c1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3cc30c33c3c0c0cf00300c0c30c3ccc3b300e0cc3b0f3230cc80f3233ccb0003
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 88699477
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d20ca39000e3a4e8e5cb38003a210000ca408040004e9020101dc3a418b407741949c001dd49d2700077000058c00000000601674000018001dc01d27000000003201
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeca41c4c003ce9071372ce000100c0038003713000e3a41c4cee5807481e000106520780000064382000f3a4e8e4ee5800038200014810e08000527481e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992557625) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4e9065003a4e9365263a4e74832901d2148300018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992557625) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 88707477
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfb862f8bd03ee001e2f4007762f8bd001e18be2f400770078bd000000000601674000018001dc00016300780078bd0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f63c5f104003df17c39000e3c5f1040770f1462d00017c508040005f1491d72ce000f0840038f17c39
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8a336e8ee58078a1e00018be2878000628438201f77c5f104ee5800038200000190e080006292382
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7c5212c07ddf14833000e3c5212c003df1471372ce000100c0038003713000e3c51c4c07d8f14833
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043303022) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039236161) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc5f001e2f8b8f17be283c500018000), (unpackWindows 6 3 5 0x7d80ee3b96e59c0038000), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043303022) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039236161) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 88715477
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38ed5b3972ce000ec840770ed262d00011b488040775ab6ac80000000c80400056d220101dc01dab2007c46d28b001f15b4a2c0077000058c00000000601674000018001f03b4a2c00774a36ac8
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5b49c4c003da4cc3b000e3b49c4dcb38000403000e000dc4c003c6d2713000128da4780005a443823b9601da478ee58000382000f5b56ce4003da51b6100000190e080005ab691e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013799737) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb56d28d803b56d58daa3b56b6946d21da569440018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013799737) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 88739477
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf8b430e4003c315c3900015c48805cb38003c2101dc3c49ab407762b8ac80000000c804077000058c00000000601674000018001dd6862b200004312201
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf0c49c4c003d71271301dc3c5a0d9cb38000403000e000dc4cee5807891e0001686247800000643823b9a01e2d24ee5800038200018910e0800062b891e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030839353) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18ae2d0c00781e2d5c5618ad71286258b400018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030839353) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 88747477
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3d3c3040c3d330f7c03c000c3c030300f000c1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30cf0030c30c330e00cc83332ccccb330e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 88755477
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bf52d41000f2d5f5060b38003d2100012d508040005f5420101e03d51ab40786afabd08370000dfa0078000058c00000000601674000018001e1a96af400000003201
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df548133c1a01eb14c003800381301e037ea4da0b38000403000f2d5204cf05807aa1e0001a96a87800000643823c1a01bf584f0580003820001aa10e080006afaa1e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039498561) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd5f5a9686fd007abeaf2d5efaa4b547ea401bc0018000), (unpackWindows 6 3 5 0x781e0d3c17059c0038000), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039498561) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 88771477
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41b799d000146de674003e28dbb80000000c8040005e6320101dc000163007736f358c0000000060167400001800000dbcc600003de0dbb8
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003713000f798dc4cee5c1b784e3b9746de139cb3800040300000190e080004c6438201dcdbc1ab40770f146ad3b960000e08ee58078a1e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972329528353) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e28dbc1b71e28dbcdb78628dbc1b798c0018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972329528353) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 88779477
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d20da39000e3a4e8e5cb38003a210000da408040004e9020101dc3a41ab407741b49c001dd49d2700077000058c00000000601674000018001dc01d27000000003201
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeda41c4c003ce9071372ce000100c0038003713000e3a41c4cee5807481e000106d20780000064382000f3a4e8e4ee5800038200014810e08000527481e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996751929) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4e906d003a4e936d263a4e74836901d2148340018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996751929) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 88795477
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23570ed26ad3b960000e08000000320172ce000ec840770ed26ad8d5c000163007c0ed28b400000000601674000018001dc000163235c0ed28b4
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc46a000dd6c0038003713000f69370ef11ada4dc3b3e2201dab2ab888076aca00000190e08ee5807691eab9601da479cb38000403
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2947823960962) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b480018000), (unpackWindows 12 3 5 0x8d7003e311ad7113e231ab807755cb3b96e59c0038000), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2947823960962) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 91843477
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ed8abdf80fbb62b8ac801ecf7bdf8007b55ef7e001ec01e2b20fbb0078ac800000000601674000018001e0000163007b62b8ac8
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f75c571640038f15c5901f63c57164003d715c59000ef7bf164003d5efc5901ed5c55f80000000320182ce000f084003e2afc59
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33033377760) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e03c498b80003df891e000157e247800062b891e00015c48e08000571291e00000190e0800062523820000fc48e08f05807891e
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf8ae2d2c003d712b4b000ef7e2d2c003d5f8b4b01f63c4accc07dd712b33000f8ae25ba0b38000403000e000e04c0038f12b4b
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042599362) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032268546946) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62b8abf0f7e003c57151e2b5c4878962afabdef7bc0018000), (unpackWindows 6 3 5 0x7d80f03c17059c0038000), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33033377760) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042599362) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032268546946) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
