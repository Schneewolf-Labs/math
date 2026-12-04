import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1126M : Machine 4 := unpackMachine4 10947175297
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ccc0333c0c0ffc333f003fc33ff0cf3c33f30cc3c33c30000c33030cccc033f0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd303f400f103fc4ccfd0ff3033ccccf3330cc0fc333f0ccf3333fcc
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f330ccccf33300cc03f203fc8cc330fcc83332ccccb3c32cc0c83c3200ccb3f32
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf30c3cc00f3303c0ff3333ccc3f333fcccf0f
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 10947191297
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333ff0cc030330ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320f0cb3c320c0c8c3fd33ff73032303f73fcc003c733cccf33033cc0ff30ccfd
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf333cccc0f3330cf3ff2300ccc333ccfc803f20cfc83f32cccc80f32cfcc83ff2
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333cc0cf0333cc3cf33c3ccc0f30c3ccff330fcc0ff33003c00cf
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 12227095297
noncomputable def c1128tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf85e7090000978f45a1c00000385e7090000900315a1c0000000000c0192890000030064a6400002830000978f15a1c
noncomputable def c1128tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71955e3de84c1c655000021307195400de84c0071978f78f2801c6400de3ca1c71900378f2864a65e3de3ca1c71978f78f28
noncomputable def c1128tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442660808003368) c1128tllll c1128tlllr
noncomputable def c1128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71554f78f856002553de3e15801554f78f856005550de3e158009540003856002550de3e15871554378f8560071c3e179c5400000f85e7150001c3e179c5401c55e3d16931929978f78a3c00025e3d16930001578f45a4c71c55e3d16931c71c3e179c54
noncomputable def c1128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442660808002108) c1128tlll c1128tllr
noncomputable def c1128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71c6400de2a1007193de3ca8471c64f78f2a1007190de3ca8471c6400002a1007190000ca8471c64378f2a10071c78f78f7000001e3de3dc0001c78f78f7001c71e85e7190071c02179c6471c70085e7190001c7a179c6471c71e85e7191c71c78f78f70
noncomputable def c1128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x29928378f799407193de85e5571c64f7a1795407190de85e5501c55e3e17955c71578f85e5571c6437a17954000978f85e5571c6400217954000900385e55719280003789400000000c50100000f78f1404a64a0000de2501c6400217954001578f85e55
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500387194309252) c1128tlrl c1128tlrr
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120294186084) c1128tll c1128tlr
noncomputable def c1128trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71c70f78f7994001c3de3de6501c70f78f7994a64a3de3de6500070378f7994071c0de3de6571c70378f7995c64a3de3de65
noncomputable def c1128trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71e3d14dc8000078f4470200001e3d14dc800000031470200070f78f45c4071c3de3d17171c70f78f45c4000078f14702
noncomputable def c1128trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1038340465) c1128trlll c1128trllr
noncomputable def c1128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c64f78c54ac07190de3152b71c64378c54ac07190003152b00968378f585c025a3de3d61771c64000c54adc64a00000c0f00000f447240c00003d14c903000003147240dc71c78f45372299280000240dc64a0000090300000f147240c025a0000d617
noncomputable def c1128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7818869756786) c1128trll c1128trlr
noncomputable def c1128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c70f45355cc00003d14d57300070f45355cc071578f5956b00025e3d655ac001578f5956b71c55e3d655adc55a3de3d64700968f78f591c055a3de3d64701568378f591dc64a00378c3f71929e3de30fc025a0de3d64771568378f591c00090035956b
noncomputable def c1128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71c70f7a165edc71c0de8597b01c70f7a165edc71c78f8597b00071e3e165ec071c78f8597b01c7037a165edc71c0008597b71928f78f65ec071c0008597b71928378f65eca64a0000d97b71928000365eca64a0de3d97b29928f78f65ec001c0038597b
noncomputable def c1128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500399074497907) c1128trrl c1128trrr
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500386203112747) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499496339627621) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x3de8437a178f8400e100085e3de00379e3d13de3c378f78f1400c50000c0000), (unpackWindows 13 3 6 0x1c71c01c70001c71c64071964a65c71501c54001571928a64a000240000), c1128t⟩
theorem c1128tllll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tllll.values = true := by
  decide +kernel
theorem c1128tlllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlllr.values = true := by
  decide +kernel
theorem c1128tlll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442660808003368) c1128tllll c1128tlllr (by decide +kernel) c1128tllll_closed c1128tlllr_closed
theorem c1128tllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tllr.values = true := by
  decide +kernel
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442660808002108) c1128tlll c1128tllr (by decide +kernel) c1128tlll_closed c1128tllr_closed
theorem c1128tlrl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlrl.values = true := by
  decide +kernel
theorem c1128tlrr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlrr.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500387194309252) c1128tlrl c1128tlrr (by decide +kernel) c1128tlrl_closed c1128tlrr_closed
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120294186084) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trlll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trlll.values = true := by
  decide +kernel
theorem c1128trllr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trllr.values = true := by
  decide +kernel
theorem c1128trll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1038340465) c1128trlll c1128trllr (by decide +kernel) c1128trlll_closed c1128trllr_closed
theorem c1128trlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trlr.values = true := by
  decide +kernel
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7818869756786) c1128trll c1128trlr (by decide +kernel) c1128trll_closed c1128trlr_closed
theorem c1128trrl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trrl.values = true := by
  decide +kernel
theorem c1128trrr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trrr.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500399074497907) c1128trrl c1128trrr (by decide +kernel) c1128trrl_closed c1128trrr_closed
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500386203112747) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499496339627621) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 12227103297
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30ccf333f340f20fc83f3
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 12227175297
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33c3333ccc3f20ff4ffd30cc3f3
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12227183297
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f300f10fc7ff000c3c30f3c0ccc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cf333ff43f230cc3f3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 14787095297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7330c0cf3000f10ccc33330000c3303000cc3300c
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff333cc0ff3303fcc03303334cccd00fc8c0f3
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 14787111297
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3cd0ccb33203370cdff300f1c3c43cd
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 14787175297
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcccff3033cccc03330ccccf300ff00ffc033f0000c33030ccfc33ff0
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03fccc03f303fc03f203fc80ffd03fc4c0fd33ff4c033
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 14787191297
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80fd03c70f1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcffcff3ffcc3f3ffcb033cfcf03f
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 16067135297
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f433cc003c7300c000c330303c0c0f00c
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ffc03303fcc03f2f03f430fdcc3f4c033
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 16067151297
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc03f203fcc30ff3c0c8f03dfc0f400f1000c033cccc0f7f032
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 16067199297
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xc0ff00fc80ff3003c400300cf33303d
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 17350247297
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf30f3ccfcf3300cc000c0c0300033033cc
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3f2f0fc803f20c3c730f10c0cb03f2
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3ce00f3b03ce30f380ff3
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303fc003fcffccfff3fffcc00ff
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 17375847297
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c4fcc00c0cccf333fcc
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e3338ff2f3c83f2cfcbff2
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03fc0fcff3ff383f3cfcfff3
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3cfff3f03fc3ff
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 17388647297
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f8c3ef0f8ff20fcb3f2ffc8c3203c70f13f300303333cccff33c32
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fcff3ffcc3f33ffbffecfcc0ff
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 17398247297
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fc8c3203c70f10fc8fcc0f333cc333003003330ccf333fcc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0fffff3cfccff3fff8cfef3f8ffe0fcc03f
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 17404647297
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3fbff2cfc8ff230f8c3203c70f13f300303333cccff303f2
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff3fcc3f3cfccffe0ffb3fefffbff3
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 17407847297
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8cfe3fc83f2cfcbff2c3c7fcc03c7ccc00c0ccc3f30c32
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcffcff3ffcc3f33ffbffecfcf03f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 18627095297
noncomputable def c1145tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8b6601d9ea00048065a1c001361968726a980767a80001a7d86026a9800050c000000006026a480001808b520000602389800050c
noncomputable def c1145tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a9d9f653c9aa601d94f22d9807653c8e2601d94f13488076c349aa767d9ea22d9d9f67a88e2767d9ea1348d9f6c34
noncomputable def c1145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2442092046248) c1145tlll c1145tllr
noncomputable def c1145tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818b6767e94f0004d9fa7d04d2367d9f82389e9f653c8e2767d94f26a9e9f653c8b67a7d94f26a9d9fa53c
noncomputable def c1145tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31350ecfb4d0268fb3f5155350ecfb4d6cd43b3ed369168003b2554d4000ec95b350003b25c4d4000ec940003f4fb25
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65811073) c1145tlrl c1145tlrr
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394941252924) c1145tll c1145tlr
noncomputable def c1145trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15350000483a470fb3ed34000006538200016194e0b1353ecfb4da4703b3ed355353ecfb4d6cd4fb3ed36916becfb4d
noncomputable def c1145trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b3500039db0268000e25c09a3ec389754d4000e76d348d9f668fa45a000120c0000ca74834d220001a3d348e9f668f
noncomputable def c1145trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481440387) c1145trll c1145trlr
noncomputable def c1145trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31353ecf9dba4703b3e76d5353ecf9db6cd4fb3e76f1350ecf9dba470000e76d5350ecf9db6cd43b3e76e9168ecf9db
noncomputable def c1145trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b353ecf9eb54d43b3e7adb350ecf9eb54d4fb3e7af1353f4f9dba470fb3e76d5353f4f9db6cd4fd3e76e916bf4f9db
noncomputable def c1145trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823604206043) c1145trrl c1145trrr
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481454043) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823553874765) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb3f5a7dacfb00767e9efb3c767d86500cafb0c0018000), (unpackWindows 12 3 5 0xa47004d2389c5b39aa69a46916e26a6cd4a9a80048000), c1145t⟩
theorem c1145tlll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlll.values = true := by
  decide +kernel
theorem c1145tllr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tllr.values = true := by
  decide +kernel
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2442092046248) c1145tlll c1145tllr (by decide +kernel) c1145tlll_closed c1145tllr_closed
theorem c1145tlrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrl.values = true := by
  decide +kernel
theorem c1145tlrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrr.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65811073) c1145tlrl c1145tlrr (by decide +kernel) c1145tlrl_closed c1145tlrr_closed
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394941252924) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trll.values = true := by
  decide +kernel
theorem c1145trlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trlr.values = true := by
  decide +kernel
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481440387) c1145trll c1145trlr (by decide +kernel) c1145trll_closed c1145trlr_closed
theorem c1145trrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrl.values = true := by
  decide +kernel
theorem c1145trrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrr.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823604206043) c1145trrl c1145trrr (by decide +kernel) c1145trrl_closed c1145trrr_closed
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481454043) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823553874765) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 18627175297
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcfdc3c4cfd0fcbfcccf30fccf330030f0c0ccc0f300f1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfc330fcf3f3ffcc0ff
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21187055297
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc0f30fcc0fc0ff000c00f033c00cc
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0f343f20fcf03f
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 21187063297
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f20f340f20fcc00d00c40f1333003033c0ff03f300cd
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 21187079297
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fc83f303fc3f13f300f13fc003033c03f033303cd
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 21187095297
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3f20fcf33f03c4ccc3f30cf000c03303fc03cd
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 21187103297
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc0f20fcb03f03c4fcc0cc4ff000c0cf033303cd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 21187111297
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff333fcc003c433cc0fc3330cccf33333cc
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cfcc803f203fc80f3230f340fcd33f343f32
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f03fcccff3300fcc0ff
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 21187119297
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc8333c0fcfcc03c4ff000c0cf033303cd
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 21187135297
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 21187159297
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f30fcc03c4ff000c0cf00fc0ccc
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0fc83f3c0ff0ff
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 21187175297
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3fd0fcb03f03c4ccc3f303f000c0cf03fc03f1
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21187183297
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30ff43f2c0fcfcc03c4ff000c0cf033303f1
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 21187191297
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21187199297
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83f3c0fcfcc03c4ff000c0cf033303fd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 22470247297
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43cc00c00cc3330fcc
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0f383f300fc0ff
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 22479847297
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc3ce0fcc0ff3fc4cf10fc4fcc00c0ccc03c43f2
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 22486247297
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3fc40f133c4ccc00c03303f303f2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 22489447297
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc3f20f3b03f3fc40f133c4fcc00c0ccc0cc40f2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 22492647297
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf303fcccff333ccc000c03f0ccc33033cc
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32ccfc43ff1cffc403f1cc3c43cf1cf3c433f1
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f303f38cfce033cc03cecfcc803f203fc8c3ce
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffcc0ff33fccc03f33cfc0cff
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 22502247297
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 22518247297
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f0fc40f133c4ccc00c03f03f30ff1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 22521447297
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc83fec0fccf10fc4fcc00c0ccc03c4ff1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 22524647297
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 22527847297
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc00c0ccc03c43f2
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 23747047297
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf03fc3fccf20fc8fcc00c0ccc03c4ff2
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 25027095297
noncomputable def c1171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x138a807a7a800120196c70004e865b1caaaa01e9ea000069fa18000000000602aa480001808f120000602aaa800050c
noncomputable def c1171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8f2a01e94f2aaa807a53c4e2a01e94f13188000e34aaaba7e9ea138ae9fa7a88f2ba7e9ea1318e9fae34
noncomputable def c1171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459540367272) c1171tlll c1171tllr
noncomputable def c1171tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c63a7e9fc0004e9fa7e04c6201e9fc00988003e4c4e2ba7e94f23cae9fa53c0013a7eb110098bf43e4c
noncomputable def c1171tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x262fd3f5140003f4fd2502623d3f5179550003d250000fd0ca055550003d25c554000f49631e0003d25
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1171tlrl c1171tlrr
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932097393980) c1171tll c1171tlr
noncomputable def c1171trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x270fd3f5571553f4fd55e554fd3f55631e0f4fd55c5543d3f5579550f4fd5502703d3f5555553f4fd55
noncomputable def c1171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26c000e65d31e000068f4c79a7e9a3e31e000048300000194e0800068653825554000120c0000ca7483
noncomputable def c1171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413301136725) c1171trll c1171trlr
noncomputable def c1171trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5543d3ebad5550f4faebc5543d3ebaf1550003aeb001201ce36c004e8738db5554000ebaf9550003aeb
noncomputable def c1171trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x262fd363ce31e3f4faeb026200363cf9553f4faeb8c783d3ebad5553f4faebc554fd3ebac09c3f4faeb
noncomputable def c1171trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41891986155) c1171trrl c1171trrr
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41673832855) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465942080853) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x69fa00f4fd3c7a7e86500cafd0c0018000), (unpackWindows 12 3 5 0x8c7804e23caa715aaaa98c4098f2aac554aaa80048000), c1171t⟩
theorem c1171tlll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlll.values = true := by
  decide +kernel
theorem c1171tllr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tllr.values = true := by
  decide +kernel
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459540367272) c1171tlll c1171tllr (by decide +kernel) c1171tlll_closed c1171tllr_closed
theorem c1171tlrl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlrl.values = true := by
  decide +kernel
theorem c1171tlrr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlrr.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1171tlrl c1171tlrr (by decide +kernel) c1171tlrl_closed c1171tlrr_closed
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932097393980) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trll.values = true := by
  decide +kernel
theorem c1171trlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trlr.values = true := by
  decide +kernel
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413301136725) c1171trll c1171trlr (by decide +kernel) c1171trll_closed c1171trlr_closed
theorem c1171trrl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trrl.values = true := by
  decide +kernel
theorem c1171trrr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trrr.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41891986155) c1171trrl c1171trrr (by decide +kernel) c1171trrl_closed c1171trrr_closed
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41673832855) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465942080853) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 25027111297
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb3cd0ccb33203370cdff300f1c3c43cd
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf3c0cf333cfc8ff2ffc80f3
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffffcf03fccfccff
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 25027175297
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc3c333f0cc0cf33f3f0000c330303cfc3f00c
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffdf03f43ffd3fff7ffcc03f303fcc3ff3000f1
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3fcfcc0ff30ffcc33f3f00ccf0f3fc3ccf3f3
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 25027191297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3f70f103f43f2ff33ccc3f33c0c00c0c3033300f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 4547079357
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cc3f30fc80cd00c80330034fcc03c4c0c00c0c30333030d
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 4547159357
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03c4c3df0f7ccc3f33c0c00c3c303333fcc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f03fcf30fccff30fcbc3333f7cfdc0c8cf3
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 8387159357
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403dff300f130f4cccf330c0c00c3c30f030fcc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfc0ff3cc3f33fccc33f0cfcfdfcf4cfd0fc8cf3
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 21187159357
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7fcc03c4c3d3333ccc00c3c30f030fcc
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f0ffcf30fccff30fcbc33fcf4cfdf3f4cf3
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 719871377
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc30e0fc800e00ccfcc03c4c0c00c0c3033300cd
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 719951377
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f1003f4c0fd0c03030cc000c03030cc0c033cc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3300cc00f300fcc0f0e0c03b300e00c380033
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 745463377
noncomputable def c1181tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31c00c733cc3cf33f3cc3c333f0cc000c030cccc33033cc
noncomputable def c1181tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003733f13cfc7f3f13c3c7f0f1c03c430f1cc3c433f1
noncomputable def c1181tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1181tlll c1181tllr
noncomputable def c1181tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f0cd0cf3733cd0c33730cdf0034c0cdf0334f0cd
noncomputable def c1181tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfbc3f200cfb033e00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1181tlrl c1181tlrr
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1181tll c1181tlr
noncomputable def c1181trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3e3fcf8cf3ef3cf83f3efccf80f3e0ccfb333e3ccfb0f3e
noncomputable def c1181trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff8f3fefcff80ffef0ff833fe00ffb03fe30ffb33fe
noncomputable def c1181trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c1181trll c1181trlr
noncomputable def c1181trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcf03f330fcfc3f33fffbfffef3ff83ffecfff803f3
noncomputable def c1181trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cfcff3f303fcfcff3
noncomputable def c1181trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1181trrl c1181trrr
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1181t⟩
theorem c1181tlll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlll.values = true := by
  decide +kernel
theorem c1181tllr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tllr.values = true := by
  decide +kernel
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1181tlll c1181tllr (by decide +kernel) c1181tlll_closed c1181tllr_closed
theorem c1181tlrl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlrl.values = true := by
  decide +kernel
theorem c1181tlrr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlrr.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1181tlrl c1181tlrr (by decide +kernel) c1181tlrl_closed c1181tlrr_closed
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trll.values = true := by
  decide +kernel
theorem c1181trlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trlr.values = true := by
  decide +kernel
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c1181trll c1181trlr (by decide +kernel) c1181trll_closed c1181trlr_closed
theorem c1181trrl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trrl.values = true := by
  decide +kernel
theorem c1181trrr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trrr.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1181trrl c1181trrr (by decide +kernel) c1181trrl_closed c1181trrr_closed
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 751863377
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f200fc8f0cd003c7c00dfc337f0cc0cf33f00c000c3f0303c3330031
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff3fc3cc33f33cfcc0f3efc0ccf33efc0f8333efccf8f0f3
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 751871377
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33403f20c33730cd3c334f0cc0cf33f030000c0f030fc03000f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcf3033fc0ccf0f30ccfb333ef00f8f03efc0f80f3e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 751895377
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330cf8f3efcf8c3e00c83f200fbc3e
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33ccff3303cfcf3
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 751903377
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dff3003103c4c0d
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc8c3ef0fbfcd3337ccd3f340f2
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3fcfbc33fccfcf3
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 751911377
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fcbfcc03c4ccd3333ccc00c3c30f030fcc
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fcfbc33f0f833e3cf8cf3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 751951377
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fcbfcc03c4cfd3333ccc00c3c30f030fcc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fcfbc33f0f833e3cf8cf3
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 751975377
noncomputable def c1188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c1188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7fccf3303cc3f300f1
noncomputable def c1188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1188tll c1188tlr
noncomputable def c1188trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330cf8f3efcf8c3e0cc83f200fbc3e
noncomputable def c1188trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33ccff3303cfcf3
noncomputable def c1188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1188trl c1188trr
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tll_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tll.values = true := by
  decide +kernel
theorem c1188tlr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tlr.values = true := by
  decide +kernel
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1188tll c1188tlr (by decide +kernel) c1188tll_closed c1188tlr_closed
theorem c1188trl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188trl.values = true := by
  decide +kernel
theorem c1188trr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188trr.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1188trl c1188trr (by decide +kernel) c1188trl_closed c1188trr_closed
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 751983377
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c43f1f3f7ccc3f33c0c00c3c303333fcc
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccf3efcfbc3e0fc8c3e0cfbc33
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 18627095397
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1190tll c1190tlr
noncomputable def c1190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccc0333f37fcd0fc8c33
noncomputable def c1190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0fccff3ffccc3f
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trl.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trr.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 18627103397
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dff3003103c4c0d
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0fccff3ffcfc3f
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
