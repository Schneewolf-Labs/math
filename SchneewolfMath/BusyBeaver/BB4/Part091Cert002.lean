import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c285M : Machine 4 := unpackMachine4 9538304637
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc33f0c3cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15938304637
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0f00c100c0c3000f30c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc3ccc8f32fccbcc3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 17218304637
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfccc333cbc0330fc0cdf0c803c00c0c300304332
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 22338304637
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0cc80cd0f34cc30cf0ff000f0f3000c0c3033c00c1
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 779904637
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c303030c3c01
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f32c3370320ccbf32
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 811904637
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0340c1c304cc100f303c00c303030c3c01
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3ef0fbc33ccc8f32c337c320ccbf32
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 837504637
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33ccf32c334332cccbf32
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 840704637
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f038cf33cc8332cccbf3203340c1c30403c00c0c30c0070cd
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 843904637
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203370cdc0c80c100c0c3000f30c1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0eccc8f32fcc8c33
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 847104637
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203370cd30c80c100c0c3000f30c1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0eccc8f32fccb033
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 853504637
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c3cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fc3bcceff38332f0383cd0334ccd3f3430e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 856704637
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33cc0cd0cc800e00040c100c0c3000f0c0d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 859904637
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f03800e3038c33f0c80cd00c803c00c0c300304332
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 869504637
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10337cfc00f3c3cfff3cf03fc3c3000c0c3033c3ff0
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe3cfbf3efff8332f0f8fcdf3343cdff3433e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 872704637
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccbc3e33cf33203370cd0cc8f32
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 875904637
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3303040cd00c0c3000f3c32
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 879104637
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3303040cd00c0c3000f3c32
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 885504637
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f343c13ff3ffc03040cd
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33ccf3e0ccbc3e0cfbf3e
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 888704637
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433c03040cd33c0ff000c0c303cc003c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc33e3f34332f0fbf3e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 2178304637
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf32c334332cccbf32
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3458304637
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33cc8332cccbf3203340c1c30403c00c0c30c0070cd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 4738304637
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3000f30c1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc33ccc8f32fccbc33
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 16258304637
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcc8cf3f3cf33203370cd0cc8f32
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 17538304637
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc332f0cccf303040cd00c0c3000f3c32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1163904637
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300380ce0f380cd00c803c00c0c300304332
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1195904637
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfcfef0f8cfe0ff80cdf0c803c00c0c300304332
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 8898304637
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff30f340c1033433200f0cf03fc033000c0c303cc033c
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 591424637
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c030f03c3c0ccf0003c3f3c0f3f03ffc0303c
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c312tll c312tlr
noncomputable def c312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83ccd0cf343fcd0033430cd033f000c100f040ccd
noncomputable def c312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30030c0cc300f0c030303c3800030300c0f03
noncomputable def c312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c312trl c312trr
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312trl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trl.values = true := by
  decide +kernel
theorem c312trr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312trr.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c312trl c312trr (by decide +kernel) c312trl_closed c312trr_closed
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1231424637
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033f0003c0c0f0333c3c3c00cf0000c030303c0c0fcf0
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0f0e003cc0cf30cf34033200f0400cd0c334030e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 95424637
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00c3c0f0f0033c00330000c030303c0c00f30
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0303c00cf0fff00cfc0f3f00ffc0003c
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c10033400c10fcf000fc033f00cc1
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c3803320cf340fcd0ff340f32
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 223424637
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c0300cc80f3200c3830cd0cf3403c1033f000c1003343fcd
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 415424637
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c316tll c316tlr
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c030e03c383fcd0f33433cd00cc830cd00f0400cd033f0333c0fcf000fc003040ccd
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 479424637
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f040cfc0ccf03f3c003f00001
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c383fcd033343ccd0cf340332
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 543424637
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c030e03c3800320f33433cd0ff340332
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 607424637
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c1003340cfc0ccf03f3c003f000c1
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c0f0e0000c03320f33433cd0ff34030e
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 735424637
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c0ccf0fff03f3c0f3f0000f03f303c3c0f030000c030300ccc00cf0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0e030cc03320cf343fcd00c3800cd0c33400c1003f00cfc00f040ccd
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 863424637
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003f0303c3ffc0003c0ccf00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c330ccc83f3200c3833cd0ff3400cd0030403c10c3340332
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1055424637
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0fff0000f0fcf0003c0f0f0033c0f3f0
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c100f0400fc0f0f0333c0fcf00cfc
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc030e03c383fcd033343ccd0cf340332
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1119424637
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc033303ccc03c30000c030303c0c0fc30
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003c0c0f0f3f03c3c00cf03f3c0fff0
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c323tll c323tlr
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e03c383fcd0f33433cd00cc830cd00f0400cd033f0333c0fcf000fc003040ccd
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1247424637
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff0033c0fcf03cfc0003c
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc00f300fcc0f0e0ff34033200c380c33
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 127424637
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0303c00cf0fff03cfc03ff0000f0fcf0033c03cf00c3c000300c0c0f0303c3c033f0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c033e03cf8033203f343fcd03cc803cd0033430cd003043f3c003f00cfc00f0433cd
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 191424637
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000f0303c030f0f3f03c3c00cf03f3c0fff0
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00c340f0d0033400c10fcf000fc033f003c1
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033e03cf80c320f33433cd0ff340332
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 255424637
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e0330c3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 447424637
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0f0f0033c00330000c030303c0c030f0
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0303c00cf0fff00cfc0f3f00ffc0003c
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33403c10033400c10fcf000fc033f00cc1
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033e03cf803320cf340fcd0ff340f32
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 511424637
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34033200cf800cd0c33400c1033f0030100f0433cd
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 575424637
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e0330c3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 639424637
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ccc0f3300fcc03c30000c030303c0c0fc30
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f0303c030f0fff0033c0fcf03cfc0003c
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd0333400c10fcf000fc033f003c1
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c0c0300c0c0f3e0ff34033200cf80003
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 767424637
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e033cc3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 831424637
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0f3300fcc0ff300f0c0fc30000c030303c0c03330
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c030f03c3c0ccf0003c3f3c0f3f03ffc0303c
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33343f0d0033430cd0c0343c0d033f000c100f04330d
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf80f3e003cc003e0cf343fcd00cc80c3e
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 1151424637
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf03f3c3ffc0003c0c0f00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3e033cc3fcd00cc8033e0033430cd033f000c100f0433cd
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 1279424637
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c003f0303c3ffc0003c0ccf00cf03f3c0f030000c030303c3c0f3f0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff300cf80f3e033cc33cd0ff3400cd0030403c10c3340332
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2784637
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc833c03040cd33c0ff000c0c303cc003c
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 67104637
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80c303040cd0f34ff000f0f3000c0c3033c033c
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 198304637
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc380cc30c33403c1003340332003f0003c0c0f0f030000c03030003c000c1
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 201504637
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c033200c3800c1000c03030000f000cd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 207904637
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc300038030e0000c00cd000c8003c000c03030003040332
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 214304637
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380c30cc80cd0f3400e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 217504637
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c383cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 230304637
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 239904637
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c30330f3003300f8033e0c30c00cd300c8003c000c03030003040332
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 246304637
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd33340c10ff0ffcfff03c1
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf803e3f37fcd0cc833e
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 249504637
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80cd0f3403e0cf0ff000f0f3000c0c3033c00c1
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 2819104637
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03320330c00c1000c03030000f000cd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 7939104637
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9219104637
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c3cd03040cd0cc833c3fc003c3cc003030c033033c0001
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 14339104637
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 22019104637
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc80cd0f340c30cf0ff000f0f3000c0c3033c00c1
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 387104637
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332030c0cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 454304637
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d6600039a8b598000e6a2c9600039a8b59200012300020d51c984d98000e6a0002000048cb25200012312948000180000000006000448000180b2520000601364800048c
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa8988040002a3971103ac01cd3300070d514e40000000c80536b00034cc75ac000d331d6480034cc039801ce6a00e4806aac4b26c000d332d6b00034cc
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965618641320) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75ac01cecc6d6b0073b31b26c01cecc40eb0073b314dac01cecc53648073b31759201cecc5d648003525b252000d4953648003525b592000d496d648073b31
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c39a98980000d513034dac01a9899d6b006a626b5ac01a989ad64806a626b26c01a9899364806a626039201cd554000006a892759201a98980eb006a626
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894202161) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536884517) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 13 3 5 0x5ad675ac9b580eb5936001d6b25d64a6c9039364a40020000), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965618641320) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894202161) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536884517) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 457504637
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c3547781cc70d51de0639201aaf11c9b80039a8039201aaf11cca00034cca3280001230002000048c651200012328948000180000000006000448000180651200006000020d51d98
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe60073a29639801ce8a68ca00035256512000d495cca00035256518000e8a40002a262010000a8edc468c70d514ec001c35453b1cc70d514ec0000000c8040020003525
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2802211692000) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18e4807355d000001aa2499462a387510398a8e1d458e62a38751039201cd5740e62a3b7396398a8edce59462a387390398a8e1ce58e62a387390000a8edce59462a3b739
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cca0d51c33a32835470cdcc70d51c3300003544c0c0070d51c33a31c35470cc0e6006a8d2639801aa349cc70e6a626a32801a98980070e6a626a31c39a9899946006a8d2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978369746470) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44271417) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 13 3 5 0x519473294639cc7000e6518c7300e63289639207240020000), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2802211692000) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978369746470) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44271417) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 460704637
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f0ff0f3c03f0ffc3f3003c3c3000c0c303cc0cf0
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c10c343013ff3ffc0304cfcf3f3f3c0cf0f3c03f03fc
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c833200cb032ccc83cd3f34ccdfc340cdf337fcd
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0fcc3030ccc30f0c30e3c38c0ecfc800ef03bf0e
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 463904637
noncomputable def c356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x726e000e6a12e4800048c739200012300020d51d9872520000600002000048c0000000060004480001804a520000601c94800048c
noncomputable def c356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39c000d3b12ec0073dd073b001cf741c9700034ec4bb0000f741cec0003dd07392000d331c9c0003dd003b0000f7400ec0073dd0
noncomputable def c356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337938884) c356tlll c356tllr
noncomputable def c356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7252000d4940002a262010000a8edc4400200035254b9c01cd3b1ce700734ec739c000d3b00070d514ec039c01cd3b00000003201
noncomputable def c356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739c01d30c5c970074c31039c01d30c52e70074c314b9201d30c5ce48074c314b92000d495ce48003525039201d30c40070074c31
noncomputable def c356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337515301) c356tlrl c356tlrr
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298959185132) c356tll c356tlr
noncomputable def c356trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x739201edd85ce4807355d039201edd852e4807b761739c39d30c40e4807355d725c39d30c40e70e74c314b9c39d30c52e4807355d
noncomputable def c356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aa2480e70e7b7614b9c39edd85ce70e7b761739c01edd840070e7b761725c01edd840e7007b7614b9c01edd85c970e7b761
noncomputable def c356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879553889) c356trll c356trlr
noncomputable def c356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39c39a9899ce7006a626001c39a9899c970e6a626725c01a98980e7006a6264b9201a9899ce4806a626001c01a98992e7006a626
noncomputable def c356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce60073a2b7398000e8ac0e60073a2b4b9801ce8ac0e60003a2b739c39a98980000d513037258000e8ad2e60003a2b
noncomputable def c356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298974287398) c356trrl c356trrr
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61337937446) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894206513) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731aa201a80018000), (unpackWindows 11 3 5 0xe7392e701ce725c0039ce4a5c90392e4a40020000), c356t⟩
theorem c356tlll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlll.values = true := by
  decide +kernel
theorem c356tllr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tllr.values = true := by
  decide +kernel
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337938884) c356tlll c356tllr (by decide +kernel) c356tlll_closed c356tllr_closed
theorem c356tlrl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlrl.values = true := by
  decide +kernel
theorem c356tlrr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlrr.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337515301) c356tlrl c356tlrr (by decide +kernel) c356tlrl_closed c356tlrr_closed
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298959185132) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trll.values = true := by
  decide +kernel
theorem c356trlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trlr.values = true := by
  decide +kernel
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879553889) c356trll c356trlr (by decide +kernel) c356trll_closed c356trlr_closed
theorem c356trrl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trrl.values = true := by
  decide +kernel
theorem c356trrr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trrr.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298974287398) c356trrl c356trrr (by decide +kernel) c356trrl_closed c356trrr_closed
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61337937446) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894206513) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 470304637
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc383320f34fcdff3430e
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 473504637
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f37c0d0334ccd0f0400d00043010304c0d
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30e3c3bf0e0038c0eff340320ccbc0e
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 476704637
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00f0c3cf0f0f3c
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cd03043c13ff3ffc0c040cd
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c38f0efc38c0e00c8332003bc0e
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 479904637
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303f0c033303ccc00c30000c030303c0c03c30
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c3ffc0003c0c0f0fcf0003c0f0f0033c0f3f0
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00c0400c100f040cfc0ccf03f3c003f00001
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300c380f0e0300c3fcd033343ccd0cf340332
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 486304637
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 495904637
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f0ff0f3c03f0ffc3f3003c3c3000c0c303cc0cf0
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100343013ff3ffc0304cfcf3f3f3c0cf0f3c03f03fc
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33200fbfcd0f34fcd00c80cd3334f0df03430dfc37ccd
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0ccc3fc0c0c3f30cc03f00cf3ef0f833efcf8f03
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 502304637
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 505504637
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c0cf0f3c0f3000c0c30f0c3f30
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03043c10337ffcf3f03fc3ff0301
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf83320f34fcdff3433e
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 508704637
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8fcdff343323337ccd03043c103343cd
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 511904637
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0fcf0003c3cfc0fff00c0f0f0f0033c0f030000c03030003c0fcf0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cc30ff34033200cf800cd0c33400c1033f0030100f0433cd
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091
