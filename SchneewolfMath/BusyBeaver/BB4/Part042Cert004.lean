import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def c604M : Machine 4 := unpackMachine4 607588667
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff20c3bf323f34032f0cbcf2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 735588667
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff20c3bf323f34032f0cbcf2
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 799588667
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c403130f0f3c30c7f00f303c000000c003c03fc0
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38033f3cbff20038032f0c8ccd3034f0d3f37f32
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 863588667
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f100340cd30f0f3c0000c003c00031
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf2ffc830e0cc8f3200c8c32f0cbf32
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1055588667
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4c3c3cf00310300cc00000c003c00fc0
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf2ffc830e00cbc320c34ccd3f37f32
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1119588667
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff20c3bf323f34032f0cbcf2
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1247588667
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10034c3c0000c003c00f3c
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c3803303cfcf200cbc32fccbff2
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 111588667
noncomputable def c611tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xdc167779437069dde529d119ab74a741d6add29d076ab74a74e72add0015d50f1cb700006512dc0000f1c000000080001400080800520a3c70dc002234c
noncomputable def c611tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x69d50d40026754350005071404000020a1500059d50d69d2feabe400000214069d1feabe4370c9dde52d81feabe4b60bfaaf90000a1c501
noncomputable def c611tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 59096135572) c611tlll c611tllr
noncomputable def c611tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xa74e5feab69d07bfaadb700119a34dc3ae72a5b70eb9ca94dc001da65b70007699401484d63d37000758f6dc001d63d00576558f4dc004668d
noncomputable def c611tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xc190001c08000828702c37c9df2d70dfae7cb5c0f0001c0b0dd677cb5c3769df2d6d82fbfaadb607efeab69d1fbfaada74befeab70de677cb5
noncomputable def c611tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 179601930925) c611tlrl c611tlrr
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 52909109) c611tll c611tlr
noncomputable def c611trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x30dc76ad76c37466b5db4ac01ef6a14fc9d954b4ac01ef5ac371d6b5d853d67655214f69d954b08c0011220004d63458002558d1614f0084ca853e676552
noncomputable def c611trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd2beb97f2b0a5feb9d2ded46677080379c9dc2dede727708034769dc2ded1da7708034759dc2dedbfae60b4ac046f9aded1d67708035199dc2
noncomputable def c611trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 209910017398) c611trll c611trlr
noncomputable def c611trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x82b7efbfab4adfbefead2b1efbfaa0ad1befead2b46fbfaa0af97efead2be5fbfa8dc39f29de37077ca77adc1df29deb70e7ca77a0ac7befea
noncomputable def c611trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xc29c9dd3cf0a7ae74f3c2959dd3cf0a5a774f3c2999dd3cf7b401f06bded011c26c03484f05bd2bbefbfab7b401f05b00d765c16f7b7ae60cb
noncomputable def c611trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 140374700010) c611trrl c611trrr
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 208960141778) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30738178) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 2 6 0xbfa7faeb9e72bef7ef46f1ef466765e5fc9d99d69d59d1da1d675421301120a008007000), (unpackWindows 10 2 6 0xc37a74b70370dedc29b6000d005000), c611t⟩
theorem c611tlll_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tlll.values = true := by
  decide +kernel
theorem c611tllr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tllr.values = true := by
  decide +kernel
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 59096135572) c611tlll c611tllr (by decide +kernel) c611tlll_closed c611tllr_closed
theorem c611tlrl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tlrl.values = true := by
  decide +kernel
theorem c611tlrr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tlrr.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 179601930925) c611tlrl c611tlrr (by decide +kernel) c611tlrl_closed c611tlrr_closed
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 52909109) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trll_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trll.values = true := by
  decide +kernel
theorem c611trlr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trlr.values = true := by
  decide +kernel
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 209910017398) c611trll c611trlr (by decide +kernel) c611trll_closed c611trlr_closed
theorem c611trrl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trrl.values = true := by
  decide +kernel
theorem c611trrr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trrr.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 140374700010) c611trrl c611trrr (by decide +kernel) c611trrl_closed c611trrr_closed
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 208960141778) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30738178) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 175588667
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730d003700d0334f3c00c4f000000c0030f00f1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3f3cbff20cf83323cc8c323f34032f0cbf32
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 239588667
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd000c830cdcc3c4000dcc3340031003c4303c0000030003c0f030f1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c33c30f30030ccfb333e0c30c033e30cf8c03e3c0cbf032f00fbc33e
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 431588667
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3403103c400d30f033c0000c003c00f3c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0cff2ffc833efcc8cf200cbc320ccbcf2
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 495588667
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10034c3c0000c003c00f3c
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3ffc833e330ff323f34032f0cbcf2
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 559588667
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e330cccd00cbc3200c40f10000c0030f000d
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 751588667
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3e33cc33e00cbc323cf8ccd03c400df0f00003000c3c00c7ccd
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 815588667
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0034c0df034031f0c7c000000c0030f00f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc33f0f833ef0c803e30f8f3e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 879588667
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33400d33340310000c0030f00f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0cbc3e0cfbf3e
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1135588667
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10034ccd30f0f3c0000c003c00031
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ffc833e33cff3200cbc320ccbcf2
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 127588667
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f3400d00c40f10334c3c0cf0f000000c0000f0f3c
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c3f3c8ff2ffc8f32fccbc3200c8c320cc8cf2
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 191588667
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10034c3c0000c003c00f3c
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fff20cfbf323f34032f0cbcf2
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 255588667
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10034c3c0000c003c00f3c
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cfbcf200cbc32fccbff2
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 447588667
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3cf003103c4f000000c000c00c3c
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fff20cfbf323f34032f0cbcf2
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 511588667
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c43313300fc00000c003c00c3c
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcf2ffc833e00cbc320c34ccd3f37f32
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 575588667
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10034c3c0000c003c00f3c
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fff20cfbf3200cbc320ccbcf2
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 639588667
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10034c3c0000c003c00f3c
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf80030c0fcf200cbc32fccbff2
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 767588667
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfff20cfbf323f34032f0cbcf2
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 831588667
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10034c0d30f0f3c0000c003c00031
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffc803e0cfbf323f34032f0cbcf2
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1087588667
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4c3c3cf003133003c00000c003c00fc0
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcf2ffc833e00cbc320c34ccd3f37f32
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1279588667
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10034c3c0000c003c00f3c
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03cfcf200cbc32fccbff2
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 69988687
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef0380320034c0df03400e
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 73188687
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d003700d33c40f1c3c7cf13cc4331ccc4c3100c7031f0c7f31
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb33230c8032c0cbc3233340cdc334f0d0c3730dfc37ccd
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff033c3830ecc38c0e003b00ef03bf0e
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 76388687
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c403130c7c31f000c3c00030003003c3c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e303bc0ef034032f3c400d3037032
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 79588687
noncomputable def c635tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c635tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3c3c0cf303c3303cc000f0c3c
noncomputable def c635tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c635tlll c635tllr
noncomputable def c635tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fcf0031c0c7c31
noncomputable def c635tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d3037cf103c70f133c400d
noncomputable def c635tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c635tlrl c635tlrr
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c635tll c635tlr
noncomputable def c635trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340cdcc34f0dfc370cd
noncomputable def c635trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bf32003b33230cbc320cc8f32
noncomputable def c635trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c635trll c635trlr
noncomputable def c635trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf0ef03830ecc3bf0e
noncomputable def c635trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c635trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c635trrl c635trrr
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tlll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlll.values = true := by
  decide +kernel
theorem c635tllr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tllr.values = true := by
  decide +kernel
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c635tlll c635tllr (by decide +kernel) c635tlll_closed c635tllr_closed
theorem c635tlrl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlrl.values = true := by
  decide +kernel
theorem c635tlrr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlrr.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c635tlrl c635tlrr (by decide +kernel) c635tlrl_closed c635tlrr_closed
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trll_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trll.values = true := by
  decide +kernel
theorem c635trlr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trlr.values = true := by
  decide +kernel
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c635trll c635trlr (by decide +kernel) c635trll_closed c635trlr_closed
theorem c635trrl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trrl.values = true := by
  decide +kernel
theorem c635trrr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trrr.values = true := by
  decide +kernel
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c635trrl c635trrr (by decide +kernel) c635trrl_closed c635trrr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 85988687
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7c3c00c4c31f00003c00030003000c3c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300c0320034c0df03400e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 89188687
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef0380320034c0df03400e
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 92388687
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef0380320034c0df03400e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 101988687
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f80320034c0df03403e
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 105188687
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f80320034c0df03403e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 111588687
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c4c31f0c7c0000030003000c3c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03e3037c0d00c8c3e
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 121188687
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf0f3c30f3cc0c0f3c3cfc033003c00c000003000f0030c0
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037cf1c3c4cf10034f31fcc4c3100c7031f0c40f1
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb33200c8ccdf3340cd3c37f0dc337032
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 133988687
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f3c3c33000c0c303cc03c00300cc00c000003000f003f00
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c400dc3c7f3103c4cf1ccc7c310cc7031fcf003130c4f31
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c8ccdf3370320334f0dfc3430d3037c0dcc370cd
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3fc3b30e3c3bc03f03b00e303bf32ccc8f32003830e
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 137188687
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf0cc00000c003c00c3c
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c34cf1ccc40f1c3c7cf1
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032c334ccdf337032
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf0efcc830ecc3bf0e
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 143588687
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f3cfcf00313300c3c0000c003c03c3c
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc37cf103c70f133c400d
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb0323337ccd00c8c32
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc0c0c3c30ff0e0c3b30e3c3bc03
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 149988687
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c00f303cf0f0f00fc00c000003000f000cc0
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c400dc0340f1c3c7c31c0c4c31ccc4cf1
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc833230cbc32cccbccd00cb0cdcc340cd3337032
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc3300fc033c0f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 153188687
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f0f0f3cfcf3f003303c000000c003c00c3c
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dc3c4cf1f0c733103c7cf1
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332f33403203370cd3337032
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf0efc3bc03f03830e003b00e303b30e
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 156388687
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f3cfcf00313300c3c0000c003c03c3c
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33430dcc340cdf3c400d03c70f133c700d
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b3323ccbf3230cbc32f334032c0c8332
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc3bc03fc0f30e303bc0e0c38f0e
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 159588687
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cccc0030c0cc3003c00000003000cc0033c00
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40331f0cc7c0310f0f33c3c000c7cc31
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc830cdcc334030d00037c00df3037c30d
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0c0c033f00fc30e030c8fc3200c38f003
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 165988687
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc3700d3037c0d33c7cf1ccc40f1c3c400d
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbccd00cb0cdfc340cd3337032
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3efcfbc03f0f833e00fb03e30fb33e
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 169188687
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf0cc00000c003c00c3c
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c34cf1ccc40f1c3c7cf1
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032c334ccdf337032
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3efcc833eccfbf3e
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 172388687
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18ecf514b7a09ddc4d2de80009cb400000087152de800016840003bb3d450000871ca04002f67ab9c00000008a04002800040800000000402f458000100000a043ae700004f47281
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16eeece9ac05be3b3a6b016f8ee3b4805b804eed2016eeee3b4805b8008a3b002227766c80003bac89600018eb2258000010e382000a2775974002f71d65d0001d9e8e08008f71d9b2
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788788272205) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xee3a2777b3d63b877718ecddd9810e009c00200010000), (unpackWindows 4 3 5 0x16e5bd00028000), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788788272205) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 175588687
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf0cc00000c003c00c3c
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c34cf1ccc40f1c3c7cf1
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032c334ccdf337032
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03330cf3efcc833eccfbf3e
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 181988687
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33003cc00c30330c03c3033c00ccc0330000000030000f00000c0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331f0cc40031f00c7cc310f0f33c3c3f300303ccc0f3333c
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33400320cc37330d0c337cc0d00c34000df03c7ccf1f0037c30d
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c33f30cf0033f00cf303f30f8033e030c8fc32030fbc33e
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 185188687
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf0cc00000c003c00c3c
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c34cf1ccc40f1c3c7cf1
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032c334ccdf337032
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cf3efcc833eccfbf3e
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 191588687
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f33300cc3003c00000003000cc0033c00
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c7c331003c7c0310f0f33c3c000c7cc31
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cb30cd000cbc30df0037cc0d00c3430cd
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cf3030330cf0033f0c8033ef0cf8fc03
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 453988687
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 457188687
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 460388687
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 463588687
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f00cc0d00c800e00c40f10000c0030f000d
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 469988687
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 473188687
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 476388687
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c800e00c40f10000c0030f000d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 479588687
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f00cc0d00c800e00c40f10000c0030f000d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 485988687
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c803e00c40f10000c0030f000d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 489188687
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc030034c0d00c803130c7c000000c0030f00f1
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 492388687
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10034c3c0000c003c00f3c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc300fbc03fc0c332033403230c8f32
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 495588687
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00cc0d00c803e00c40f10000c0030f000d
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 501988687
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c40c00000c003c00cc0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc300fbc03fc0cf0d0034c0d0c34032
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 505188687
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d00c803e00c40f10000c0030f000d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 511588687
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf00310cc4cc00000c003c00c3c
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03030c032303430d3c3403e
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 517988687
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0300c800d303400e30c4c3c00c4c000003000f0000f1
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 521188687
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f3cfcf00313300c3c0000c003c03c3c
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc03430dcc37cf103c70f133c400d
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb0323337ccd00c8c32
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc3bc03fc0f30e303bc0e0c38f0e
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 527588687
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd30f0f3c0000c003c00031
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f303fc0f0c33c3b0030cc8f32303bc03
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 533988687
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0300c800e303803103c403c0000c0030f000d
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 537188687
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03003403230380310000c0030f00f1
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 540388687
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0320038c0e00c40f10000c0030f000d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 549988687
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03303403200f803103c7c000000c0030f000d
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 553188687
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f80323037c0d00f80f130c7c3130f00003003c0000c400d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 556388687
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c83cd0034ccd3f34f3c00c4f000000c0030f00f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30ffc33cfbc03fc0fff230fbcf2fcc8cf23fc833e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 569188687
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cc3e00c83323cf800d00c40f130f00003000f003cf00cd
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3138788687
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334000d300340cf1003c4c0f1333c400310ccf3333c0c0f000000c0033000cc0f0c031
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330f3f30cf0033c30c300f0cccb303200cc8003203334cccd0c0cb3332
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 8258788687
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00c8c03f00c03103c403c0000c0030f000d
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 9538788687
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0034032f00c0310000c0030f00f1
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 21058788687
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00d00cbc0303f00310000c0030f00f1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 22338788687
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffcc330ffc0300c8332fc0c00d00c40f130f00003000f003cf00cd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 709988687
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef0380320034c0df03400e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 713188687
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730dc034c0df034cf1f3c40f10cc7331c3c400d
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbccd00cb0cdfc340cd3337032
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccf0efc3bc33f03830e003b00e303b30e
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 716388687
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c4c3c0000c00f003c3c
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef03b0323037c0d00c800e
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 719588687
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f3c30f3c3cfcf3f003303c000000c003c03cc0
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334f0d0c3730dfc3700d3037cf1c3c4cf10037c0d
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e3ccbf32c03bc320ccb032f33403230cb332
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cfcf3cccff3303cf033f0cff0ecc38f0e00cc333
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 725988687
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3c00c403c0000c00f000c3c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc00e3037c0d00c8c0e
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 729188687
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33003bc0d00c8c0e003403103c7c000000c0030f0c0d
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 732388687
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33003bc0d00c8c0e003403103c7c000000c0030f0c0d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 741988687
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3300fbc0d00c8c3e003403103c7c000000c0030f0c0d
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 745188687
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f80323037c0d00f80f130c7c3130f00003003c0000c400d
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 751588687
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300fbc0d00c8c3e003403103c7c000000c0030f0c0d
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 761188687
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d0034c0d00c4f3cfcf00f130f3f00f303c000000c003c03c3c
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff333cfbc3e0cfbf3e00f80320cc8ccdfc340cdf334c3e
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 773988687
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ef0380320034c0df03400e
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 777188687
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f3c30f3c3cfcf3f003303c000000c003c03cc0
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c7f310cc733103c7cf1
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8ccdf3340cd3c37f0dc334032
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33c3bf0ef0cfc0e0c3b00efcc800e303b30e
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 780388687
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c3103c4c3c0000c00f003c3c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330038c0ef0380320034c0df037032
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 783588687
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c7f3cf0f0f3c00c7f00f303c000000c003c00c3c
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d0337c0dc034c0d3c34cf1f3c40f13cc7f31c3c400d
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e303bf32ccc8f320038c32f0c80323337ccdc0c8332
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3f3cff330ccf33303cc033c0ccf0e0c3b30efc3bc33
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 789988687
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f0031f0c403c0000c00f000c3c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc00e3037c0d00c8c0e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 793188687
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303bc0e00c8c0df03400e03c4031f0c7c000000c0030f000d
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 796388687
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303bc0e00c8c0df03400e03c4031f0c7c000000c0030f000d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 805988687
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e00c8c0df03403e03c4031f0c7c000000c0030f000d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 809188687
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f80323037c0d00f80f130c7c3130f00003003c0000c400d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 812388687
noncomputable def c707tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c037f00d003c40cf1000343f3c000c7f0000000030000c0f3f031
noncomputable def c707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8f0320ff34ffcdfff34f3cdfcf3403cd3c337f0cd0cf340fcd
noncomputable def c707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c707tll c707tlr
noncomputable def c707trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e0ffc8fff2fffc833f23cfc8f0f203cc830f2fc3cbf3f2
noncomputable def c707trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff3effcf8f033fccf80f3e00cf8333e3ccf83f3e
noncomputable def c707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c707trl c707trr
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c707t⟩
theorem c707tll_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tll.values = true := by
  decide +kernel
theorem c707tlr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tlr.values = true := by
  decide +kernel
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c707tll c707tlr (by decide +kernel) c707tll_closed c707tlr_closed
theorem c707trl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707trl.values = true := by
  decide +kernel
theorem c707trr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707trr.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c707trl c707trr (by decide +kernel) c707trl_closed c707trr_closed
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 815588687
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cc03ef03403230f800df0c40f130f00003003c0000c4c0d
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 825188687
noncomputable def c709tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c709tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf10037f31fcf0031f0c40f1
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c709tll c709tlr
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccf3ef0f833efcf803e00c83323334f0dfc340cdf334c3e
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tll.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tlr.values = true := by
  decide +kernel
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 837988687
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc03f3003f0030300f0c000c0033000000030000f0000f00
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1000340c310ccc43f310c0f03c3c3cf00cfc03ff000031
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50112) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f332ffcc80032fc0cbfc323f334f3cd0cc343f0d3c334ffcd
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcccf0333f0ccf33303038330eff3cbf3f2fffc83f0e
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50112) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 841188687
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc38f033fc0c8f0cd000c8330e303c40031003c4303c000003000cc0f0000d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 847588687
noncomputable def c712tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf0333ccccf0f33ccc0f0f03c0000030000c0f3f03c
noncomputable def c712tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c4c0f1c00c400f1c03c7c0f1
noncomputable def c712tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c712tlll c712tllr
noncomputable def c712tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337fcf100037000d0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c712tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccdf33343ccdcf3370ccd3c337f0cd03334cccd
noncomputable def c712tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c712tlrl c712tlrr
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c712tll c712tlr
noncomputable def c712trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc80332c0cc8c332f00cb3032000cb0032300cbf032
noncomputable def c712trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30efc038030ec0c38300ecccc8f332fcccb300e
noncomputable def c712trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c712trll c712trlr
noncomputable def c712trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf033fc0cc00f3fcc38c0330cc3b330e3cc3bc033
noncomputable def c712trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf3333cfccf33f3cc0cf3f03ccf0f3fc3cf0cf3
noncomputable def c712trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c712trrl c712trrr
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c712t⟩
theorem c712tlll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlll.values = true := by
  decide +kernel
theorem c712tllr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllr.values = true := by
  decide +kernel
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c712tlll c712tllr (by decide +kernel) c712tlll_closed c712tllr_closed
theorem c712tlrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrl.values = true := by
  decide +kernel
theorem c712tlrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrr.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c712tlrl c712tlrr (by decide +kernel) c712tlrl_closed c712tlrr_closed
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trll.values = true := by
  decide +kernel
theorem c712trlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlr.values = true := by
  decide +kernel
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c712trll c712trlr (by decide +kernel) c712trll_closed c712trlr_closed
theorem c712trrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrl.values = true := by
  decide +kernel
theorem c712trrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrr.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c712trrl c712trrr (by decide +kernel) c712trrl_closed c712trrr_closed
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 853988687
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8fcdff34ccd03c400df337f3cf0f0f3c00f00003000f0030f0031
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cffce30ccf33fc3830e3c3bff2fccbcf2f03bcce
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 857188687
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37f0df034f0d333400d00c40f130f00003000f003cf0c0d
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cffcefc3bccef0cc30e303bc0effcbc32fccbcf20038f0e
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 860388687
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcbc323f34ccdf337fcd03c4f3c00c4f000000c0030f000d
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cfcceff3bf333c3bc0e0c3800ef3cbff2303bf0e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 869988687
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc03c300fcc03cf0033000000030000f0003f00
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334330d0fc34000d0f0f00031003c40c0d
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf2fcccbff32fc3cbf0323cf34ffcd000cbfc32
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccfc333cccc3f3efffc80c3e0ccf8f033
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 873188687
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c0000c0030f0031
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf3efcfbc323337ccd00c833e
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part042
