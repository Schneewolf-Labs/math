import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1110M : Machine 4 := unpackMachine4 23045837547
noncomputable def c1110tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2e72a025aedcc000b0025aedcc0172a4b52da380172a0012da38ce72a0012da38ce72a4b52da38000aa00000ba40000074ce96940172a4b5d3b9c000006ba6710000000000001000172a000001000000000009694000aa6ba67ba4
noncomputable def c1110tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2e739025b4ca9000b96a5b4ca9000b900002ca9000000012d2810000099d2d281000b9025b4ca90000000002281000b96a5a96e42e7396a5a96e4000b9025a96e4000b06a5aedcc000b9000096e42e739025a96e40000074ce2281
noncomputable def c1110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817119312408012) c1110tll c1110tlr
noncomputable def c1110trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5000095360000574ce9536017390000048a000004b5d3382000050000048a000056ba6748a000054b52d765000054b5dbcc1000050012d765000b96ba77ca90000500017ca90000574cf7ca9017394b5dbca9017394b52d765
noncomputable def c1110trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6a5ae997000b96a5ae9e72e7396a5ae56e2e739025ae56e000b96a5ae56e00000025ae997000054b5d3866000b96ba6755e017394b5d355ece7394b52d4d2ce7390012d4d2017394b52d4d2000b90000055e000b9025ae56e
noncomputable def c1110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25533581808850) c1110trl c1110trr
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817183736941737) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x4b5d36a5ae025ae4b52d0012d6a5a9025a974ce9000096ba6700000), (unpackWindows 5 4 5 0x2e73901739000b90000500000), c1110t⟩
theorem c1110tll_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110tll.values = true := by
  decide +kernel
theorem c1110tlr_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110tlr.values = true := by
  decide +kernel
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817119312408012) c1110tll c1110tlr (by decide +kernel) c1110tll_closed c1110tlr_closed
theorem c1110trl_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110trl.values = true := by
  decide +kernel
theorem c1110trr_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110trr.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25533581808850) c1110trl c1110trr (by decide +kernel) c1110trl_closed c1110trr_closed
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 3) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817183736941737) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 3845877547
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1f0c703130c4cf1f3f30fc33f303c000300003f0031
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf333b00ef03bcce30c8ffdfff43fd3fc7ff1cff7c32
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1285917547
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0fc3c3f3f0fcf00f000fc00003c000300f0c0fc
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc7f0f100fc433f1fc0c430f1f0ff000313c0c4f0f1
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03bf3fd0c0cbf032fffc433fd03fc43ff13ffc4f3fd
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf38f3ce0c338f0cefc33bf3ce
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 3845917547
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c30ce00f3bf0320cff430323c03830f1000c4f031003f00000f0000c03c3c3f003f1
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 7685917547
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff313c0c40c313fff0f0fc033f0003133cf3cfc0300f00f0000003c000f0f0000fc
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3380fcf3fc3bfff23c03830ce0fcc83032fc0c833fd0f3c403f10fff7f3f2
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 10245917547
noncomputable def c1115tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x6ab00096e846a697a3303800011b15e5c66a0707262466a000026240a5070726246a690a33038567118e221c000038916143e7118e221c00007070400000000004003e70000040056700000400000000916140a500002624
noncomputable def c1115tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x6ab11b16ebc56917a37c986a917a37c9800317a37c9856910a37c986a910a37c983e917a37c9800310a37c983e718af768c56718af768c3e718a1768c6ab11b16e843e704a1768c56704a1768c56718a1768c3e910a37c98
noncomputable def c1115tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7331568512644) c1115tlll c1115tllr
noncomputable def c1115tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x11be2e31000048b0a0100018af0a0100000020a013ed51b15ef456d51b15ef400003820a01667d1b15ef43ed51b142d456d51b142d4667c00942d40ae10a382c466a17a382c40ae17a382c40aac00942d40aad1b15ef4
noncomputable def c1115tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x3ed51be7a91667d1be7a910aad1be7a916acc4a1467d667d7bb6a710aad7bb6a716acd8af467d667d0bb6a71667c7116a710aac7116a71667c0026a71001439356513ed51986a6956d51986a690aac0026a710aad0bb6a71
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5369976401) c1115tlrl c1115tlrr
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7052615451332) c1115tll c1115tlr
noncomputable def c1115trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x14000120a00151c156e1000118e0e02667d8af46d5667d8a146d50aad8a146d50aad8af46d53ed58b766b13ed44b766b156d44b766b100144a146ad6acc0133ea16acc3933ea16acd1c13ea100158af46ad56d58b766b1
noncomputable def c1115trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x56d51a648ce00151b170be3ed51a648ce6ad50a36262667c707384e0aac707384e6ad57a36262667c000384e3ed518e344656d518e34460014009282e56d4000120a0014707120a00011a618160014389282e0aac000384e
noncomputable def c1115trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4317515878922) c1115trll c1115trlr
noncomputable def c1115trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x3ef57a362fa6af50a362fa005d7a362fa3ef50a362fa56d58af58ee005d0a362fa56f50a362fa56d58a158ee56d44a158ee3ed58a158ee6acd1b150de0aad1a648d66acc00950de6acc38950de3ed44a158ee3ed58af58ee
noncomputable def c1115trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x56d57a34ccf56d50a34ccf3ed57a34ccf00157a34caf6acd7a34c7f00150a34caf3ed50a34ccf00017a31c170aad7a3390600010a31c170aad0a339066af57a362fa667d0a33906667d7a339066acd0a34c7f
noncomputable def c1115trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5975769834234) c1115trrl c1115trrr
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7042968733910) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5967081011857) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x11b162bd7a3428d8a1128518e0e240091c1c000), (unpackWindows 7 2 7 0x15b53ed5ab30aad99f0014000), c1115t⟩
theorem c1115tlll_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlll.values = true := by
  decide +kernel
theorem c1115tllr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tllr.values = true := by
  decide +kernel
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7331568512644) c1115tlll c1115tllr (by decide +kernel) c1115tlll_closed c1115tllr_closed
theorem c1115tlrl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlrl.values = true := by
  decide +kernel
theorem c1115tlrr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlrr.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5369976401) c1115tlrl c1115tlrr (by decide +kernel) c1115tlrl_closed c1115tlrr_closed
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7052615451332) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trll_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trll.values = true := by
  decide +kernel
theorem c1115trlr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trlr.values = true := by
  decide +kernel
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4317515878922) c1115trll c1115trlr (by decide +kernel) c1115trll_closed c1115trlr_closed
theorem c1115trrl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trrl.values = true := by
  decide +kernel
theorem c1115trrr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trrr.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5975769834234) c1115trrl c1115trrr (by decide +kernel) c1115trrl_closed c1115trrr_closed
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7042968733910) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5967081011857) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 15365917547
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff3c03830ce0c0c803f10cff7f0323c0c4f0fc000c4c03c00003c000003f030f1
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 16645917547
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc303f3c0fc3c3f3c03c00003c000300f000fc
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc403f10cfc4f0f13c0c7f0310c3c7f0f1
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338f00efc03830320cff4f3fdfcff7f032
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3cefc33833ce3cf380fff
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 20485917547
noncomputable def c1118tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x57d26d76512c56f800007a570014e5d92cd1c0053800003472f95c00000d1c15f4875d944b000000001c9140000192c7245057d200000200000000000080255520000020000001764b080000005d96c914
noncomputable def c1118tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2f95c1d766d6c00539b5d9b5b1f9e265b5eb649558996d7ad9057e265b5eb640053875d9b5b255620075eb6415f8801d7ad91fbe05d96e95c9ef800007a5715be05d96e95c9ef81765ba571f9e20075eb64
noncomputable def c1118tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 558414468082012) c1118tlll c1118tllr
noncomputable def c1118tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x564b35f3900015766d7ce4000065b245010000001c9140400002c72450100014000d7ce457e75d96d7bc0000000021406f9555d96d7bcbe55400075e70015f0001d79c0057d765b5ef0000064b08501
noncomputable def c1118tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x9ef94000d55c55be55d9b55719ef9596d765555be5000355717ef94000d55c67be50075d95556f9596d765555be50075d9550057c00029d24015f5d9467497ef9401d76555fbe565b5d955
noncomputable def c1118tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 837093421000521) c1118tlrl c1118tlrr
noncomputable def c1118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 837125322206572) c1118tll c1118tlr
noncomputable def c1118trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x57e71d7aef89be555b5ebbe26f9551d7aef8915fbd96e99605f9ef65ba65810057c75ebbe2457ef007a65817e7bc01e99604000565b5d97d9ef95766d55c400050075d97d955bc01e99606556f65ba6581
noncomputable def c1118trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x57c000048d8015f5d92d2360001592c7389800055d96ce26be554000048d857e70000070a00015764b1c2800050000070a15f9db5ebbe24015f65b5d99d9559c00001c2800050001ce26
noncomputable def c1118trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1509370294153) c1118trll c1118trlr
noncomputable def c1118trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x57ef65b5e0ae7e7bd96d782b9f9ef0075e0ae955bc01d782b857ef0075e0ae955bd96d782b95be55d96dca67ef95765b7299fbe50001dca615f9db5d989195be50001dca69ef940007729a7be55d96dca6
noncomputable def c1118trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15fbdb5d96e5df9ef6d765b9715fbc75d96e5df9ef1d765b97955bdb5d96e5c00006d764b1700015b5d96dfc015f6d7662b60057c75d98adaf9556d7662b60000075d92c5e556f1d765b97
noncomputable def c1118trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 837093915255478) c1118trrl c1118trrr
noncomputable def c1118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96650143359558) c1118trl c1118trr
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 558437513254257) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1765b6d76475d965b5c01d75d92d92c70001c0000), (unpackWindows 11 3 6 0x1f9ef15fbe556f15f9e7be57ef955be50057ef955000140000), c1118t⟩
theorem c1118tlll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlll.values = true := by
  decide +kernel
theorem c1118tllr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tllr.values = true := by
  decide +kernel
theorem c1118tll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 558414468082012) c1118tlll c1118tllr (by decide +kernel) c1118tlll_closed c1118tllr_closed
theorem c1118tlrl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlrl.values = true := by
  decide +kernel
theorem c1118tlrr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlrr.values = true := by
  decide +kernel
theorem c1118tlr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 837093421000521) c1118tlrl c1118tlrr (by decide +kernel) c1118tlrl_closed c1118tlrr_closed
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 837125322206572) c1118tll c1118tlr (by decide +kernel) c1118tll_closed c1118tlr_closed
theorem c1118trll_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trll.values = true := by
  decide +kernel
theorem c1118trlr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trlr.values = true := by
  decide +kernel
theorem c1118trl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1509370294153) c1118trll c1118trlr (by decide +kernel) c1118trll_closed c1118trlr_closed
theorem c1118trrl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trrl.values = true := by
  decide +kernel
theorem c1118trrr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trrr.values = true := by
  decide +kernel
theorem c1118trr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 837093915255478) c1118trrl c1118trrr (by decide +kernel) c1118trrl_closed c1118trrr_closed
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96650143359558) c1118trl c1118trr (by decide +kernel) c1118trl_closed c1118trr_closed
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 558437513254257) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 21765917547
noncomputable def c1119tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc60007ad72770000d1c960007ad7000001c91400000008015480002007d20000800538000d1c
noncomputable def c1119tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x9d50075e92581b66f6cc606d9bdb2581766f6c9e21d7b59054196ed649e265bb593181766f6c
noncomputable def c1119tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22556306788) c1119tlll c1119tllr
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x1651eb9e0719c0355710051d765f719c75d95515f002a52659c75d95596700d55c4015bb654100500d7ce40157b654100064b140454196edcc0000021404000724501000ccb140675400a949
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23555332004) c1119tll c1119tlr
noncomputable def c1119trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x96765b671719dbb718900565bce5719d7b718916566f9e067c59be7819675edc62659dbb7189
noncomputable def c1119trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x9d500048d8015b6502e0056f340b801401ce260050001c295a400070a7e90001c2801576502e
noncomputable def c1119trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213097306565) c1119trll c1119trlr
noncomputable def c1119trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x9f16d96e7e7c5765b9f1656d96e7c001bccb17c676d98af8001764b171655d96e7f19d7662be9f165b82da59d7662be9f11d782da59c01dcaec6700772b859475e0b616565b82da59db662be
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23555215926) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170800113537) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x6f365b6d95d91d7007000), (unpackWindows 8 2 6 0x9f1c6796716515f9d5005000), c1119t⟩
theorem c1119tlll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tlll.values = true := by
  decide +kernel
theorem c1119tllr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tllr.values = true := by
  decide +kernel
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22556306788) c1119tlll c1119tllr (by decide +kernel) c1119tlll_closed c1119tllr_closed
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tlr.values = true := by
  decide +kernel
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23555332004) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trll.values = true := by
  decide +kernel
theorem c1119trlr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trlr.values = true := by
  decide +kernel
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213097306565) c1119trll c1119trlr (by decide +kernel) c1119trll_closed c1119trlr_closed
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trr.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23555215926) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170800113537) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 23045917547
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fcf0ff3f0fcf03f0f0fc00ff3c03c003f00fc000003c000300f0c0fc
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1fcfc403f13c3c7f0f10cfc7f03103cc4003133ff3cffc3c0c430f1
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc0380ff2fc0c833f20ffc8f3fdfcff7fff10ffc4fff10cff43032
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3ff3bffce0fffff3ce03f3833ce3c33bf0ce3cf383fce
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 72997547
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33800330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 136997547
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33800330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 264997547
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33800330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 456997547
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33800330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 712997547
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef33b00dffc400d30cb3f1c0c43f1c3f000030000fc00c4ff1
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 840997547
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33803330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 904997547
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330ccccec034c32f338ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1096997547
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c403100000fcc3f3031
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c323fc7ff1c034c0e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 73037547
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f10cc4f3100c43fc3ff0c3103f03c0cf000c00003000c300cfc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf033f3bff23338c03f3cbc3233cb3cdc3343cd30c8ff2
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 137037547
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f338c0330cbff1c034ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 201037547
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3373cd0c343f1c03730d00c40fc0ff0cc000000c03f00331
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cf033f38ff2333800333c8f32c3c8332c0c8c32cccb3f2
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 265037547
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fccec034c323338003
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 393037547
noncomputable def c1133tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31300c4c0fc333f0c3fc0c0f03c3c000000c00000f000fc
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30df0c37c00d33037cc0d0cfc43ff130cc400f100fc4c00d
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1133tll c1133tlr
noncomputable def c1133trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0f03b3332cc3cb3cf2cc0c83c32f0337cccd0c0cb3c32
noncomputable def c1133trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0c3c033f00c03033cf3830033c3383cce3f338f003
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1133t⟩
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tll.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tlr.values = true := by
  decide +kernel
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133trl.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133trr.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 457037547
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc3233380030fc400d00000fc00c700d
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 521037547
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0330c800e33383f100000fc00c700d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 841037547
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf343f1c0370cd0ff0ffc00000fc33f0031
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfce30cc3333fcbff2f0c8cf2f3c8cce
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 905037547
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cce30cc3f100000fc00c700d
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 1033037547
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3233383f100000fc00c700d
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1161037547
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc370cd003700d0c340310cc40fc00003c00ff03f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccccce3f3803333c8ff230c8f3203c80ce
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 137077547
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338c0330cbff1c0f4ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 201077547
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc703d0fc73f13fc70fc00c7cc00000cc003f3031
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cccef338c03c0c8c32ccf4f3dfcf700e
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 265077547
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00cccec0f4c32f338ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 393077547
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f103f30fc000003cc0f0031
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fc0e333bccec0f4c32cfc4ff1ffc4c0e
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 457077547
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03333bccec0f7ff100f4c32cfc70310fc70fc00000fc00c4ff1
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 521077547
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cccef33800ec0f4c32c038ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 713077547
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c0c43f1cfc70fc0003c0003f0031
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30ccc32c0f4c3df0f4cce
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 905077547
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f338c3330cbff1c0f4ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 1033077547
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338c3330cbff1c0f4ccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1161077547
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef3380ce00f703d30cb0ce
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 73117547
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c4cf1f3c70fc000303c03f0031
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3333bcce330cc323fc7ff1c0f7c0e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 137117547
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc3233383f100000fc00c703d
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 201117547
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fcce330f00ec0f4c323338ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 393117547
noncomputable def c1153tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7f0bd8b670542b8ad6c9dcae2b5b17c2f62d9c0000092c50000f80b140000000801b4801cb146d40072c50002f80b14
noncomputable def c1153tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2940000d1d000002140400092c50100080b1405b480005017f0ae2b67106cd825a471b3609691b50000501
noncomputable def c1153tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 102051130780) c1153tlll c1153tllr
noncomputable def c1153tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x15000d6e04542096f6d9dc825bdb709e2b577141b1cba545c6c72e9510058ad7d0506c72e94971b1cba525fc25be761
noncomputable def c1153tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1bc8f82b957f082b9e25bc8d82b959f2360ae567725bdb8115000f6e0677003db8115096f6e057c20ae789
noncomputable def c1153tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169382992769) c1153tlrl c1153tlrr
noncomputable def c1153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22548582181) c1153tll c1153tlr
noncomputable def c1153trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7df8ad7f0675e2b5fc115f8ad7f0577e2b5fc115f62d7f0577d8b5fc16f2be0ae567caf82b959d762d7f05f7d8b5fc1
noncomputable def c1153trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c6c0012360053e040b8016f8102e41b00048d801402502e5050001c0801400090a6e900740b8014d8102e
noncomputable def c1153trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 77644957442) c1153trll c1153trlr
noncomputable def c1153trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7dfae2c2da75eb8b0b615fae2c2d977eb8b0b6c27be072b977ef630b671b00050fb09cd81caec273e072b9f7ef630b6
noncomputable def c1153trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x309e0ae2cbc2796f61cd06e0ae2cb71b82b8b2c01403e04371b825cafb09e0972be6e900d810c0165be043
noncomputable def c1153trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 70565589694) c1153trrl c1153trrr
noncomputable def c1153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 70531421246) c1153trl c1153trr
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170875431829) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x96f82b825ae2be03e0360bd800f00d009007000), (unpackWindows 16 2 6 0x7f05f06e9c277df5df15f9dc71b41b9d76d46d2150005000), c1153t⟩
theorem c1153tlll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlll.values = true := by
  decide +kernel
theorem c1153tllr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tllr.values = true := by
  decide +kernel
theorem c1153tll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 102051130780) c1153tlll c1153tllr (by decide +kernel) c1153tlll_closed c1153tllr_closed
theorem c1153tlrl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlrl.values = true := by
  decide +kernel
theorem c1153tlrr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlrr.values = true := by
  decide +kernel
theorem c1153tlr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169382992769) c1153tlrl c1153tlrr (by decide +kernel) c1153tlrl_closed c1153tlrr_closed
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22548582181) c1153tll c1153tlr (by decide +kernel) c1153tll_closed c1153tlr_closed
theorem c1153trll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trll.values = true := by
  decide +kernel
theorem c1153trlr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trlr.values = true := by
  decide +kernel
theorem c1153trl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 77644957442) c1153trll c1153trlr (by decide +kernel) c1153trll_closed c1153trlr_closed
theorem c1153trrl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trrl.values = true := by
  decide +kernel
theorem c1153trrr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trrr.values = true := by
  decide +kernel
theorem c1153trr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 70565589694) c1153trrl c1153trrr (by decide +kernel) c1153trrl_closed c1153trrr_closed
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 70531421246) c1153trl c1153trr (by decide +kernel) c1153trl_closed c1153trr_closed
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170875431829) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 457117547
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d00c433100000fc0ff03f1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33f380c3330cff230c8f3233c8cce
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 521117547
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f100c703100000fcc3f00f1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cccef338cc3cc38f0e30c8c0e0c3bf0e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 841117547
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfcce33cfc0ec0f4c323338ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1033117547
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccccecff4c323f383f1c0f43fc00000fc00c70fd
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1097117547
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33f38c323338cf30ff703dc3f403100000fc0fc73fd
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1161117547
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff43f1c0f40fd0ff003100003c003f0331
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce33cc3f33fc8cce30c8cf20fc83ce
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1292197547
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33803cf3c3cb00320c0c8c00e00fc400310ccc400fc00000c0c00cff00fcd
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 2572197547
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30ce0003cf0f2c00c830323003800cd0ccc403f10cff000003030000fc000c40fcd
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 3852197547
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ff1ffc43cdfcc43f10cc73313cc73f1
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2ff3403230c8ff2
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcf38fce333bcce0f3bfce
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 7692197547
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc40fcd0ccc40031030c43f310cff000fc033f0c0c0000000f0033f003ffc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0c338c00e33c383ccec3fcb03f23cfc8f0f20c0c83f323f3c8fff2
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 8972197547
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ff1ffc43cdfcc43f10cc73313cc73f1
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2ff3403230c8ff2
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcf38fce333bcce0f3bfce
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 10252197547
noncomputable def c1165tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15403a5f90b9500e97e4caa874eed4294a0007b502aa874eed4000280e97e4caa8001ed400550007b502aa8001ed4000000097940000000040000025931000000c9a5e5154a0007b50
noncomputable def c1165tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc988a04000012f281ce549da5f9159527697e4a6549da5f90000000228101549da5f9154a00e97e4a52803a5f90aaa00e97e4a65403a5f9339500e97e4caa803a5f90b9527697e4
noncomputable def c1165tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483106850788) c1165tlll c1165tllr
noncomputable def c1165tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x173b4bf2a4aaced2fca9ce7274bf2a559c9d2fca9a67274bf2a4002ed2fca9a53274bf2a72ac9d2fca9553274bf2a405c9d2fca9000074be0540029d2fca92ab274bf2a4b9c9d2fca9
noncomputable def c1165tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa874bf3472aa1d2fcd1a65474bf344b951d2fcd1565474bf3473951d2fcd1000a03db2a699ced2fca9ce73b4bf2a4b9ced2fca95533b4bf2a694ced2fca95673b4bf2a40551d2fcd1
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482393443497) c1165tlrl c1165tlrr
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80933505) c1165tll c1165tlr
noncomputable def c1165trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56549ddb3469952776cd101549ddb34554a00f6cd1a52803db344b952776cd12aa803db34699500f6cd1ce5403db344b9500f6cd1a52874bf34405500f6cd1565403db3472aa00f6cd1
noncomputable def c1165trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5528001e8980552593a26a654001e898b950007a265654001e89b3950007a26a5280002878002a59348acaa8000287a94a00003822aa80000e0954a0000382000a00012280550000a26
noncomputable def c1165trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544731577553) c1165trll c1165trlr
noncomputable def c1165trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac9a54f805ca76953ea67203a54f8b9c80e953e567203a54fb39c80e953e553203a54f8aac80e953ecab203a54f8002800953ece5474ee89954a00e9db2017203a54fa94c80e953e
noncomputable def c1165trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcaa803a69b800800e963f2ab274ed36954c80074daa532001d36b2ac9d3b4da2ab2001d368aaa1d2ca4e0172001d36b39ca76953e56729da54fa99ca76953e000074b270b2ac80074da
noncomputable def c1165trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797965718846) c1165trrl c1165trrr
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795941780006) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463003839697) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d3b4b2674b13b4b26901d200240038000), (unpackWindows 20 3 5 0xce734ce559c9739a532aa672ac955901734a5154a65542aa99caa9952b2a2e5402a80028000), c1165t⟩
theorem c1165tlll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlll.values = true := by
  decide +kernel
theorem c1165tllr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tllr.values = true := by
  decide +kernel
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483106850788) c1165tlll c1165tllr (by decide +kernel) c1165tlll_closed c1165tllr_closed
theorem c1165tlrl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlrl.values = true := by
  decide +kernel
theorem c1165tlrr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlrr.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482393443497) c1165tlrl c1165tlrr (by decide +kernel) c1165tlrl_closed c1165tlrr_closed
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80933505) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trll_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trll.values = true := by
  decide +kernel
theorem c1165trlr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trlr.values = true := by
  decide +kernel
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544731577553) c1165trll c1165trlr (by decide +kernel) c1165trll_closed c1165trlr_closed
theorem c1165trrl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trrl.values = true := by
  decide +kernel
theorem c1165trrr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trrr.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797965718846) c1165trrl c1165trrr (by decide +kernel) c1165trrl_closed c1165trrr_closed
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795941780006) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463003839697) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 16652197547
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33803ff3c3cb00320c0c8c00e00fc400310ccc400fc00000c0c00cff00fcd
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
