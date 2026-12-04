import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1028M : Machine 4 := unpackMachine4 510639277
noncomputable def c1028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c1028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303340c0d00c3400310f03030cc0f33000f1
noncomputable def c1028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1028tll c1028tlr
noncomputable def c1028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e33cc800f200fc8cc3230f34cfcd300c8c332
noncomputable def c1028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3f030c30c0c0330cf8cf3e0000c3303
noncomputable def c1028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c1028trl c1028trr
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1028t⟩
theorem c1028tll_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tll.values = true := by
  decide +kernel
theorem c1028tlr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tlr.values = true := by
  decide +kernel
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1028tll c1028tlr (by decide +kernel) c1028tll_closed c1028tlr_closed
theorem c1028trl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trl.values = true := by
  decide +kernel
theorem c1028trr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028trr.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c1028trl c1028trr (by decide +kernel) c1028trl_closed c1028trr_closed
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 510655277
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff43f2c0f80f100c0cf0333033d
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 510663277
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c73fcc03cc730cc000c03f0c0c33333cc
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf4033d30cf43ff1cc3c433f1ccfc73ff1
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff8c0fe00ff8cff2033c803f230fc8c03e
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c333ff830c3cc30f33c3
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 510679277
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030333033d
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 510695277
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c3fb03eccfb3fe0cf40f10fc4ccc00c00f03f303f2
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 510703277
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03eccf833d00c0ccc03c43f2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 510711277
noncomputable def c1034tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c941234a1f0003891d5400d2347d500348d1274000e240000000c00e1c000300007003285127c000e24
noncomputable def c1034tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25957ab064be15eac1907957ab0648655eac192195b8b0640076e648d30bc99a85cc2f6e6a172595b8b064
noncomputable def c1034tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 479826484) c1034tlll c1034tllr
noncomputable def c1034tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x127c99ad550002503474001b98d1d49d266b555d3800cd1da1f9adc9b30be6b726c0000031405f3800cd1d
noncomputable def c1034tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x3147029705ea66f5d380007027ce0001c0a5c1b899bd1d25ea65f6fa17a997d8706e266f61c17a99bd
noncomputable def c1034tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 173889138005) c1034tlrl c1034tlrr
noncomputable def c1034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 79430382188) c1034tll c1034tlr
noncomputable def c1034trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x74a6b5b76a1f0cd54e8748025d42007a99952927433553a00098d1c0872800090e552000243927c33553a
noncomputable def c1034trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25c265efaabe8b5b7e6b0bea661a2870997beaafa0025f9abe89ad6dfa5c2d6ef8a1d20097e6874ad6df9a
noncomputable def c1034trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31313320830) c1034trll c1034trlr
noncomputable def c1034trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x796a665c2865899970a5962665c2be1a99970af862665c2bf22665ed9fc9b997b6bf26e65ed87962665c2
noncomputable def c1034trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x30be65eacbc2fb5b8a8d27e65eacba1f997ab2df5402664b965a99970801c02502b755009992c01ed6e64b
noncomputable def c1034trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144261408194) c1034trrl c1034trrr
noncomputable def c1034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 136509495222) c1034trl c1034trr
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 16992002) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x9ad5ea6e62666e2b5b997250009003000), (unpackWindows 18 2 6 0x970870c2fbe89658651e5be1a1f49f49d7d57551d27ce74e007000), c1034t⟩
theorem c1034tlll_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tlll.values = true := by
  decide +kernel
theorem c1034tllr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tllr.values = true := by
  decide +kernel
theorem c1034tll_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 479826484) c1034tlll c1034tllr (by decide +kernel) c1034tlll_closed c1034tllr_closed
theorem c1034tlrl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tlrl.values = true := by
  decide +kernel
theorem c1034tlrr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tlrr.values = true := by
  decide +kernel
theorem c1034tlr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 173889138005) c1034tlrl c1034tlrr (by decide +kernel) c1034tlrl_closed c1034tlrr_closed
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 79430382188) c1034tll c1034tlr (by decide +kernel) c1034tll_closed c1034tlr_closed
theorem c1034trll_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trll.values = true := by
  decide +kernel
theorem c1034trlr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trlr.values = true := by
  decide +kernel
theorem c1034trl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31313320830) c1034trll c1034trlr (by decide +kernel) c1034trll_closed c1034trlr_closed
theorem c1034trrl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trrl.values = true := by
  decide +kernel
theorem c1034trrr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trrr.values = true := by
  decide +kernel
theorem c1034trr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144261408194) c1034trrl c1034trrr (by decide +kernel) c1034trrl_closed c1034trrr_closed
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 136509495222) c1034trl c1034trr (by decide +kernel) c1034trl_closed c1034trr_closed
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 16992002) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 510719277
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3303f0ccfc30330c000c33030cc033330c
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4c33d03cf400f10f3333ccc00cc4033d
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1035tll c1035tlr
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0f3cc30cf0c0cc30c30f30c30f30cc33e30fc8c03e333c8c032303c80cf200fc8cf3e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 574575277
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc30cf803ec0fb33e0cc80f10f340cc00c0cf033303f2
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 574583277
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccccf33030cc3f3c0300ccc330f0f00f3c030f0000c33030cc3c33cf0
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd33334c0cd0033700cd03337000d00c340cf1003c700f100037030d
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f200fcb333230cc83332003c8c03200cc833cdc0f34c3cdccf370332
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30330f0cc33330cc33e0c30c033e30fc8c03ec0cfb30c3
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 574591277
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83cd0cc83f23330fcc00c0cf03fc00f1
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0c3feccf80fec3fb3fe
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 574615277
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f300f10f34ff000c033033c0ccc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 574623277
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cccc3303f0c0cc33330ccfc3033f00ffc030f0000c330300f3c3300c
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803323033403cd03f37333103cc73fcccf33333cc0ccc400f1
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe033f80f3e00cf8c33e33cf8c3f233fc8ccf2303c80cf200fc8c03e
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc300f0c33c3ccf0c0cc30f30c30c330ff8cffecc30f3cc3
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 2) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 574631277
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80f10f34ccc00c0cf03fc0fcc
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 574639277
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd00c8fcc03c40cd33c0ff000c0c303cc0ccc
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c303030ccc3ccfb0fe0fcb03e0cfb3fe
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 574655277
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3c0f833eccf83fd0cc8ccc00c0cf003c43f2
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 574695277
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff80c3330f33e0fcb03e0cfb0fe
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 574703277
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f10ff4ccc00c0cf03fc0fcc
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 574711277
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80f10ff4ccc00c0cf03fc0fcc
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f0fec0f833eccfb3fe
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 574719277
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43fd0cc8ccc00c0cf03fc0fcc
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f3fe0cfb33ec3f80c3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1918567277
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30fcffb03ec3f8cc30fc4fcc03c43f000c00f033303f2
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 3198567277
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30fc0f8cc303c403033303f2
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 5758567277
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30c3c0030c0c0c30fcb03e00c0ccc03c733e
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 8318567277
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33e330c3f200c0ccc03c703e
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 12158567277
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fccf8003330c3f200c0ccc03c703e
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 15998567277
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e3fc43f2c0f80f100c0ccc3f30cf1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c3030ffb3fe000ccc3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 18558567277
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33fc0f8cc303c403033303f2
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 21118567277
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33fcffb33ec3f8cc30fc80f10fc4ccc00c00f03f3303e
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 22398567277
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff33e330c3f200c0ccc03c703e
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 24958567277
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30cfc0030c0c0c30fcb03e00c0ccc03c733e
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 766615277
noncomputable def c1058tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedb360500038003814000e3b36052689800040c0000000060268380001807e0e0000601f89800040c
noncomputable def c1058tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de01db0b1f89d9b66a001de00030b2689d9b66a09a2601d9a8014980766a07e2601d9a80149d9b66a0
noncomputable def c1058tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94087708) c1058tlll c1058tllr
noncomputable def c1058tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de01d9b81f89d9b6434000166d9b42689d9b64349a2601d90d014980764347e2601d90d0149d9b6434
noncomputable def c1058tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedb374f4efc0003b1d000e3b374f69340003b1d0000000ca0400036cd28144d0000ec771340003b1d
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32172107488) c1058tlrl c1058tlrr
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32172108844) c1058tll c1058tlr
noncomputable def c1058trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x28db36d3693436cdb4dc4d0db36d34efc0ecdb4da4d03b36d371340ecdb4d00283b36d3513436cdb4d
noncomputable def c1058trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e166d96d8078000058e01e001d96d8000006538244d00000e0b13400003823bf00000e0800059a5382
noncomputable def c1058trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029775874893) c1058trll c1058trlr
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xedb2df0c003800b7c3000e3b2df0c00a0ecd9eac4d0db36768efc36cd9da0028db367a913436cd9dac4d03b36768efc0ecd9da44d03b3676a93400039dac4d0000e768efc00039daa4d03b3676a93436cd9da
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182189763034) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182205270861) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cdb00766d9a3b340018000), (unpackWindows 11 3 5 0x77e000a3f130527344c077e268a4d089a00038000), c1058t⟩
theorem c1058tlll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlll.values = true := by
  decide +kernel
theorem c1058tllr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tllr.values = true := by
  decide +kernel
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94087708) c1058tlll c1058tllr (by decide +kernel) c1058tlll_closed c1058tllr_closed
theorem c1058tlrl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrl.values = true := by
  decide +kernel
theorem c1058tlrr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrr.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32172107488) c1058tlrl c1058tlrr (by decide +kernel) c1058tlrl_closed c1058tlrr_closed
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32172108844) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trll.values = true := by
  decide +kernel
theorem c1058trlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trlr.values = true := by
  decide +kernel
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029775874893) c1058trll c1058trlr (by decide +kernel) c1058trll_closed c1058trlr_closed
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182189763034) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182205270861) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 766695277
noncomputable def c1059tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3030cc3c333f0ccfcfc0f00c000c330303cfc3f00c
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff7c0fd0fff4fffd3ff33ffccfcf300fcc0ff3000f1
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1059tll c1059tlr
noncomputable def c1059trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff8c3fef0ff80ffe303fbc0fe00fc8c03ef00f803fe
noncomputable def c1059trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc0ff30ffccfff30cfccf3f30c3ccf0f3fc3cff3f3
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249854) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1059t⟩
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tll.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tlr.values = true := by
  decide +kernel
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trl.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059trr.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249854) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 766711277
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c30f033ccc
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33ccff2c0c83f2cfcbff2
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 766719277
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0f8cf3cfc8ff2ffcbcf3
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 830615277
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf10f33000f10f0333ff00c03030cccf3c03f30cc3c00330000c330300ccc333f0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf333cf830f3300f8cf3200fc8c33e300c8c3cd33f34c0cd3cc34ff0d03334c332
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 830623277
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0d3f034000d0c034f00d0ccc43f310f3300031030c400f1
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc8c3cd33f34c0320c334cccd3cc34ff0d303343ccd
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0cfe0c3cc3cf3330f8c33e003c803f2300f8cf3e
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 830695277
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fcb03e03c40303333c3d
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 830703277
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c0ccc3f303f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf03e3ff7ffd0fcb0fe
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 4734567277
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3e33cc3f200c0ccc03c703e
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 17534567277
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3e33cc3f200c0ccc03c703e
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 21374567277
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe0fcb03ef0f8fcc03c4ccc00c03f00f303f1
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccff3ffbffef3f83fecff8cf3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23934567277
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe03c43f200c0ccc3f3303e
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf3cff8ffefff83f3
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 25214567277
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfec0fbc3ec3f80f100c0ccc3f303f2
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf3cff8ffefff83f3
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 6078567277
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccc33c0fb033f0ccff20fcb3f203c40303333cccc3c7ff2
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 12478567277
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf3f0cccf3003f03e00cc0f100c0ccc0fc8c33
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 18878567277
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cc3f200c0ccc03c703e
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 21438567277
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3fc0f8cf303c403033303f2
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 23998567277
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcff33ff8cf3f0fccfec0fb0fe03c40303330fcc0fcb3fe
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 25278567277
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb03ec3f80f100c0ccc3f303f2
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccff3f0ffcff
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1086567277
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe03fb0fecff83f203c43f10f300300fc0ccc3f3303e
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1150575277
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343cc00c00cc3330fcc
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc3fec0f80fec3fb3fe
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1150583277
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdc3c400d0337ccc00c4c0c00c0c3033300f1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33fcbff2c0fb0f20fcb0323f37fcd03cb3f2
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1150591277
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30ff80fec3fb3fe0fc83f10f34fcc00c0ccc03c703e
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1150615277
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcf0fec0fb33ecff80f10f34ccc00c03303f303f2
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1150623277
noncomputable def c1082tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3033ccccf303fcccc3303ccc000c03f0c0c3333ccc
noncomputable def c1082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf230f340fcd33f340ff10fcc73f31003c403cd
noncomputable def c1082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1082tll c1082tlr
noncomputable def c1082trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fe303f80cfe333f8c03e30fc80ff233fc8cf3e
noncomputable def c1082trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c1082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1082trl c1082trr
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1082t⟩
theorem c1082tll_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tll.values = true := by
  decide +kernel
theorem c1082tlr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tlr.values = true := by
  decide +kernel
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1082tll c1082tlr (by decide +kernel) c1082tll_closed c1082tlr_closed
theorem c1082trl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trl.values = true := by
  decide +kernel
theorem c1082trr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082trr.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1082trl c1082trr (by decide +kernel) c1082trl_closed c1082trr_closed
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1150631277
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3c3f83f2c0fb3fe0f34fcc03c4ff000c0cf03330332
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 1150639277
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcf3feccfb0fe0ccc3cd0fc8fcc00c0ccc03c703e
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 1150655277
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fcb03e03c403033303fd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 1150695277
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcf0fe0fcb03ecff80f10fc4ccc00c03f03f303fd
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1150703277
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c0fb0fecff83f10ff4fcc00c0ccc03c43f2
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1150711277
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf03ec3fb3fe03c43fd00c0ccc3f303f2
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 1150719277
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcf3fec0fb0fe33cc3f10ff4fcc00c0ccc03c43f2
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 1214567277
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cc3f2c0f8fcc00c0ccc03c70fe
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 2558567277
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03c43f200f83cc00c00cc3330fcc
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f3c3f83fecff8cf3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 5118567277
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cc3fecff83f303f83f2c0f8fcc00c0ccc03c70fe
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 6398567277
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f303cccf33fcf3fec0fb0fe03c40303330fcc0fc8033
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 8958567277
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3f3feccfb0fe33cc0f10fc8ccc00c03303f3303e
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 10238567277
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31cf33333cccff3330cc000c03f0c0c3303ccc
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf8cff2300f803f2cfcc400f1033c8c3f2
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3cccffe033f8ccfe30ff830f3
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 12798567277
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fccff303cf3fe0ccccf3ccf83f2c0f8fcc00c0ccc03c70fe
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 15358567277
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ffc0f8cf303c403033303f2
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 17918567277
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe33cc3f200c0ccc03c703e
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 19198567277
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff33cf03ef0cc0f100c0ccc0fcbcf3
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21758567277
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fff3fec0fb0fe33cc0f10fc4ccc00c03f03f303f2
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 23038567277
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ffc3fb3fe33cc3f10fc8fcc00c0ccc03c703e
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 24318567277
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30fff0fecff8cf303c43f200c0ccc3f3303e
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 25598567277
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ffcff8cf30fcc3f2c0f8fcc00c0ccc03c70fe
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 1281767297
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3f23fcbff203c70f100c0cccf3303f2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 2625767297
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffcb003cfcb0f20fc8ff2c3c403103c4ccc00c0c0cf3300f2
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 2689767297
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffcb003cfcb0f20fc8ff2c3c403103c4ccc00c0c0cf3300f2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 2753775297
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c70f13030ccc00c0c300033ccc
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2000f0030fcb3f200c80f2c3c8ff2
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 2753783297
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 2753799297
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c303030031
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffcb003003f3f203cb0f20fc8ff2
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 2753839297
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00c80f1c3c40cd3333ccc00c0c303030031
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03c03c303cc0cf033fcbff2c3c83f2cfcb003
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 2753855297
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 2753879297
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cff2ffcb003f3c83f203cb0f233cb3f2
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 2753903297
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ccfcf33f0cc0cf3333cc0c33330cc000c03030cc030f0cc
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdc03f4c3f1f0fc7003df03c403f1003c700f1303c703f1
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1113tll c1113tlr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f203fc833f2ccfc8f3f2c0fc8c3f2303cbc0f200fcbc3f2
noncomputable def c1113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cc0033003fc00fcffc8fff233fcbcff20ffcbfff2
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trl.values = true := by
  decide +kernel
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113trr.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 2753911297
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 2817767297
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00cff20fcb3f2ffc80f203c70f1f3300303030ccc00c70f2
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 2945775297
noncomputable def c1116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333000ccc0333030000c300300c0c0000c
noncomputable def c1116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334c0f1f03c400f13c333f0ccc00c700f1
noncomputable def c1116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1116tll c1116tlr
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003cc0033003ff3f2ccfc8f3f20000fc3f2c0fc8c3f2f03c8c0cdf0334c0f200fc833f2
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1116t⟩
theorem c1116tll_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tll.values = true := by
  decide +kernel
theorem c1116tlr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tlr.values = true := by
  decide +kernel
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1116tll c1116tlr (by decide +kernel) c1116tll_closed c1116tlr_closed
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 2945783297
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f2c334ccdf3343f2
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 2945799297
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2c00c00f0fcb3f2f3340f2c3c8ff2
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 2945815297
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30031003c43ccc0c33330cccf3303330cccc33030000c0303000cc3300c
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003cc30f00fc8c3f23000c0ccd3333400cd033c70cf130334c0f2
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 2945839297
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf0521b6ce90000000ca040005b4d2813c3b26da19000036da6d03c3a86da190f0500002813c3a86c9b0000036cea1c3c3a0021b00003800381400000000600f0e8000814000f6d36050f0ec9b26c0
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21d8364d95b000f26d9d0e1d8010d95b002926db4ec07836da537002886db4ec003a1b67438760000100c0780005eaa01e0db67aa8000006538201e00436dd4078364db750001a694e08078000050f
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032211623145) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdb6a4db21b6936486cada6b64d021a00200018000), (unpackWindows 4 3 5 0x3c3a03c00038000), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032211623145) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 2945855297
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f7ccc00c40f13033c0c00c0c30f0c0ccc
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb003c3c83f233f7cfd03cb3f2
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 2945879297
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40f100c7031c3c7c0c3333c3000c0c303033ccc
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f0033fcbff2c03fcf20fcb0f2f3f40f233cb3f2
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 2945911297
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f7f0ccc00c400f1cc03030cc000c03030cc0c0f0cc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003ff3f23000cc00f0cfcb33f2303cbc0f200fc8f3f2
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 2945919297
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x3d970f581d27c00083d20749f20b80f481d27e02e03d20000765c3d2140000000000c00749f000012140001c0003485000003d94161c
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d23083d96dc5f49420b80b3d7d25202e02cf4000065c3c5011d27e03d949b0748c000005010000000031405f49400020b3d
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128226801635948) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7480000303c01d23d96df3249f480000200c000070f1470200748020f65f401d22e03d97d0000000c51c0801d200015f32
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49f48b80f519d27d22e02e05349f48020f519c000780f6504b0005883d9710c001680f65c430001c83d9412d27d20082e053
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2002488069183) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128146807872369) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x202e020b80f65c80f6483d92e03d970f0083cb80b0082c00080000c0000), (unpackWindows 5 3 6 0x749f49f4801d20001c0000), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128226801635948) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2002488069183) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128146807872369) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 3012967297
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c40f2f0c703130c40f1f333c0c333300c00c000c3030031
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03fccec338cce000cff2ffc83f233cbcf2cfc80ce
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 3022567297
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc3103c70f1f33003100c0c0c3330c31
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fccec00c00f033b0cecfc8ff2ffc8cce
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 3032167297
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc400f100cc43031cc0c43331cf33330cc0f330330c000c3300c0c3330031
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003cc30f3030cccce3000cccc330338c3f2003380cf2c33c4c0f200fc80cce
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 3044967297
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103c8c31f0c40f13333ccc00c0c0cf030031
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccfef3fb003ffc80fe0fcb3f23fcb0fe
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 3054567297
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c80f130c7c31c3c7ccc00c7c0c00c0c0c3333031
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f00333fbcfec03fff203fb3f2f3c83f23fcb0fe
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 3067367297
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2f03c83031cc0c400f13c333f0cc000c3300c0c3330031
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003fc0fe3000cc00ffcfc800fe0cfcb33f23cfc8c0fe
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 3073775297
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc3c403103c40cd333300c3033c3000c0c300033ccc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03fff2cfc8ff2000c0f2c3c8c3200cb032f0c83f2
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 3073839297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c3c4ccdf337ccc00c4c0c00c3c3033300f1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f3fcbff2c3c83f2cfcb003
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 3073879297
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc0c40f1c3c4cccf330c0c00c3c30f030031
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0f3fcbff2c00fcf20fcb0f2f0c80f233cb3f2
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 3073919297
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300313ffc3300c0c330f3f0000c0f0300cfc03ff0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff703fd03ff730fd003f700fd0c3f403fd
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc003cfcc8c0f200fc80f32cfff43032cc0c83f32
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3cc00f30f0c0fc333f0c03cf
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 3137767297
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf203c70f103cbccc00c7c0c00c0c0c3333031
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00fffcb0030fcb3f23fc8c03
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 3265775297
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c70f13030ccc00c0c300033ccc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8033c0cf3f203cb0f20fc8ff2
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 3265815297
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c400f1cc3303ccccf3333330cc0300330000c330300ccc030cc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f30c3c03f230fc8c03303334cccd033c70cf130334c0f2
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 3265911297
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f203cb0f20fc8ff2
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 3332967297
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3103c70f13333ccc00c000c3030031
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc338033c0cfff20fcb3f23fc80ce
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 3342567297
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c40f1c3c7ccc00c0c0c3330031
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc33b033003fff20fcb3f23fc80ce
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 3364967297
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c40f1c3c7ccc00c0c0c3330031
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0fec0cfff20fcb3f23fc80fe
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 3374567297
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103cb03130c40f13333ccc00c0c0cf030031
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303c0fec3fb033cfc8ff233cbcf20fcbff2
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 3387367297
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c40f1c3c7ccc00c0c0c3330031
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0fec0cfff20fcb3f23fc80fe
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 3393775297
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333403103c70f13030ccc00c3c30c033ccc
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff200cf0330fcb3f230c80f2c3c8ff2
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 3393783297
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f230c80f2c3cb3f2
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 3393799297
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f1c3c4ccc00c3c303033ccc
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f230c80f2c3cb3f2
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 3393839297
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c80f1c3c4ccd3333ccc00c3c303030031
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f3fcbff2c3c83f2cfcb033
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 3393855297
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403103c70f1f030ccc00c3c303033ccc
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f230c80f2c3cb3f2
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
