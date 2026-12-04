import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1143M : Machine 4 := unpackMachine4 1035517237
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0cfcc00f1303f4c0320033003cc000c33030000300fcc
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1035517257
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281469c38de6e0a8d0e379b8aa3438de6e0000472b18000000000600a838000180720e00006000000e37614
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x355446f3ae9001801c737405446f3ae945511bceba4a8d46f3ab90150000e275ce4000389dd390000e276a8d46f3ab9
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106312321) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a8d0003746000b1cad0380540e39d2e469c000dd1b4e7000040e73900000e0b4e40000382000a00010391a7000040e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe395b3000a01c6e8f4e70071ba3469c01c6e8f5540071d5eaa2a38dd1391aa8e3744e455001c7578a8d0071766
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724387984462) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71c8e3700e31cac0018000), (unpackWindows 14 3 5 0x2a8d151a46ab5454a8aa34ed39daaa115469c8739002a00028000), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106312321) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724387984462) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1035517277
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x53eb19d901500000e091343eb19d90150000de76cc4000379d54d0fac676668b0df58b002ac37d62c1883800018000000000600a838000180000037d54500000003281
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1166006faa3559801bea8c005006fb5644d001bed59534006fb56000a01bea8c0ab000363e9a2637d5119566000040e000a0001039166000040e9a2c000d8f80a98df5446
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076270326658) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bea01bc0018000), (unpackWindows 13 3 5 0x1569a2c054e689aacc459800295342268b31002a00028000), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076270326658) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1035517337
noncomputable def c1146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29428365f6d40000566059b2800528366058f0014a3598163c00001b4c90c00000065f403000000000000c0052870000030050a1c00000c0000000d97d014
noncomputable def c1146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1428f00364d8074a88d65f6d40528f0036607c14a3d935981f2250a3597db5014a88365f6d41d2a20d97db5029428d65f6d4052a23597db50
noncomputable def c1146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675061377872) c1146tlll c1146tllr
noncomputable def c1146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29428364d64f6250a0000d91d50a5197db74a4a89465f6dd2900002059b4c54014a0000d91d000000003140400004c90c50100001f4031404a50a0000d91d
noncomputable def c1146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x500000a0e0052800001c08a50a000007028942800001c08a74a65f6dd8929428d64d64f6250a3593593d0052997db7625474a65f6dd89
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675061082429) c1146tlrl c1146tlrr
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354658616233344) c1146tll c1146tlr
noncomputable def c1146trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x528d65f3d09429464d64a362a251935928d8014a0d97cf420052966d38899429400364a362a2500000283800056d324a0e0001597d02838a89400364a36
noncomputable def c1146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa50a3593546629428364d519a250a0d93546674a88364d519a250a0000d4668942836603d6a250a35980f5a2942800035199d2a20000d466
noncomputable def c1146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90857909179470) c1146trll c1146trlr
noncomputable def c1146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x89474d65f29b8529d3597ca6e74a74d65f29b8a51d3597ca6e74a74365f29b8a51d0d97ca6e74a88d64d5198a89466058a6e14a74365f29ba251d0d97ca6e
noncomputable def c1146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa89464d65f2b50a5000d97caca89400365f2b50a5193597cac000059b4c90351d2800d989f8a74a64d6627e51d29935989f8000500365f2b
noncomputable def c1146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183936272982654) c1146trrl c1146trrr
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 603675732169830) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354678399306254) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xd6600d980d65f0d97e059b64d6400d96605966d365f40d64d0d935b4c90000c0000), (unpackWindows 15 3 6 0x1d2a214a8a251d29475d29d14a74a89450a51474a29d2a250a29428014a000140000), c1146t⟩
theorem c1146tlll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlll.values = true := by
  decide +kernel
theorem c1146tllr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tllr.values = true := by
  decide +kernel
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675061377872) c1146tlll c1146tllr (by decide +kernel) c1146tlll_closed c1146tllr_closed
theorem c1146tlrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrl.values = true := by
  decide +kernel
theorem c1146tlrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrr.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675061082429) c1146tlrl c1146tlrr (by decide +kernel) c1146tlrl_closed c1146tlrr_closed
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354658616233344) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trll.values = true := by
  decide +kernel
theorem c1146trlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trlr.values = true := by
  decide +kernel
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90857909179470) c1146trll c1146trlr (by decide +kernel) c1146trll_closed c1146trlr_closed
theorem c1146trrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrl.values = true := by
  decide +kernel
theorem c1146trrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrr.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183936272982654) c1146trrl c1146trrr (by decide +kernel) c1146trrl_closed c1146trrr_closed
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 603675732169830) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354678399306254) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 1035517377
noncomputable def c1147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ead0e79ac0000e39e5ae0aad0e79ac082b439e6b00000366918000000000600aa38000180828e00006000000e79714
noncomputable def c1147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0b5054f35be955d53cd6fa40004f2d99d0001348ca04055000399dd414000e6740554f35be9
noncomputable def c1147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1147tll c1147tlr
noncomputable def c1147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab4000e1395a80e7953682b4000e138002b66950e00013cb8e08002800050e56a0000143805565b3d26
noncomputable def c1147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a001cf2ac00065b3483000a01cf2af5050073d662aae39e555a0ab8e79556baae39e55595750073d66
noncomputable def c1147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733717125198) c1147trl c1147trr
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643474445186) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39e72d980739e5ad9a40018000), (unpackWindows 12 3 5 0xbab50568aad5d5782ae555d5a82aead41402a80028000), c1147t⟩
theorem c1147tll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tll.values = true := by
  decide +kernel
theorem c1147tlr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlr.values = true := by
  decide +kernel
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1147tll c1147tlr (by decide +kernel) c1147tll_closed c1147tlr_closed
theorem c1147trl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trl.values = true := by
  decide +kernel
theorem c1147trr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trr.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733717125198) c1147trl c1147trr (by decide +kernel) c1147trl_closed c1147trr_closed
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643474445186) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 1035517477
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5beb19d901500000e091343eb19d90150000de76cc4000379d5cd0fac676668b0df58b002ec37d62c1883800018000000000600a838000180000037d56500000003281
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1166006faa35d9801bea8c005806fb5644d001bed59734006fb56000a01bea8c0bb000363e9a2637d5119766000040e000a0001039166000040e9a2c000d8f80b98df5446
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3076270326658) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bea01bc0018000), (unpackWindows 13 3 5 0x1769a2c05ce689aecc4598002d7342268b31002a00028000), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3076270326658) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1035517537
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54000038255511bceb84a8546f3ae1c390000e2740005da32810150000e27515446f3ae142b038de6e00000e37694aa3038de6e1c83800018000000000600a83800018000011bb46000000003281
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15870071ba3000a01c6e8d1870071ba3555001c71790aa8e3744e455001c7178a850071c5e42b0000dd180540e37536aa30000dd19587000040e000a0001039187000040e000b1bb503aa8a8e3744e
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3359738168194) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3700e31bb40018000), (unpackWindows 13 3 5 0x2158aa308556a8aab0e461c542955422a8c39002a00028000), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3359738168194) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1035517557
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1551bceb84054000038245511bceb84054000389dc390000e27555446f3ae10000000ca06a8c0e379b82ab038de6e1c83800018000000000600a838000180000038dda5000046ed281
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x461c01c6e8d5870071ba3015401c71791540071c5e555001c71780028071ba3aa2a38dd13aa8c00037462ab0000dd19587000040e000a0001039187000040e000a38dd4d8aaa8e3744e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3359738168194) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 13 3 5 0x1558aa305556a8aab0e461c02a955422a8c39002a00028000), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3359738168194) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1035517577
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3904000038205193ddf3c4054000038246513ddf3c4054000399de410000e6759944f77cf1a33839eef000038e7b5bcca3839eef02083800018000000000600a838000180000039ede500000003281
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19c80073da3000a01cf68d1c80073da3665001cf9ba8cc8e7b45e465001cf9b81460073e6ea338000e13800a0e7b62eca38000e1399c8000040e000a00010391c8000040e00013dae87b28c8e7b45e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83293058) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf601cc0018000), (unpackWindows 14 3 5 0x28ce651ca333946400a339047200a319942328e41002a00028000), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83293058) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1035517597
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab439e6b02ead0e79ac0d33439e6b0000065e918000000000600aa38000180828e00006000000e79794
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4140000e095a64f35be901540000e095754f35be90154000e677505000399d01553cd6fa59754f35be9
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aae39e555aead000384ed334000e1380554f2fd2656a000014399a8000050e000b97a5438aad0e7963e
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66a001cf2ac0028073cab56a001cf2ad5a60073d66d32e39e55595750073d6665d401cf5980004f2f483
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207147787606) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73c80739e5f97a40018000), (unpackWindows 15 3 5 0x1a66aead155ad32f755caabb35056a0ad319752aead41402a80028000), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207147787606) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1099517217
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb3940000e08002800050eb4ec38d66e405b0e359b9b3ac38d66e405500003820154000e27400055a9281000038d5a55ca3800018000000000600aa380001800000000ca06ce5000389d
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c01c6aae7670071aab000a01c6aae7698071b5600011ab520cb670071aab2da601c6d5ad3b00037462d9c01c6d5805b0e357369d9c0001438002c6adb26b3ac000dd19d698071b56
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2020513678606) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3500e31ab40018000), (unpackWindows 13 3 5 0x5a76b3ac02da769bad32da73b39d6716ceb39402a80028000), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2020513678606) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1163517237
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c00c0c3000300cc
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40f1cf30fccff330f1
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1154tll c1154tlr
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcffcecf38fce0fcf0ce30380ceffc83f2cfc8ff200383ce
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1163517257
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0320fcb3fd03f70fd00cb0f1ff300f1f33003030c0ccc3f3303d
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cffce33cc3f3cf3b0ce0f38c0effc800e0338fce
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1163517277
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f200c80fdc3f703203c4fccff30ccc00c0c30f3330f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f380cec33b00effc800e303b3ce
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1163517337
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc33cf00cfc330f0cfcc030f00f3c33330cf0c03330030c000300c0c330300f0c03f30
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0ff3000f10f3303f0c0c33033cc0cc303c0c00c30300ccffc0000c030300f0c
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8cf32003c8c332330c8033203cc8c03233ff4003230ff40cfd333f403fd03ff40c32
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff303f380cce00f3803f303c383c0e00c38300e03fc8000e0303800ce
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1163517357
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc033f0ccfc03cf00c3c330f0cf3c03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f400fd303f4033d000f40c3d03cf43fcc0f33033cc0fc30300c0f030330c0c33000f1
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc80cf200fc8cf3230cc80f32003c8cc32300c80c3233ff403fd30ff40ffd000c80332
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff3033cc0fce003cc03f3033380f0e003383c0e0c0380c0e00c3803ce
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1163517377
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f2c3f70f103f4032ff33ccc3f30c0c00c0c3033300f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cf380ce0f383f3cc38c0e0c3800ecfc8ff2c038f0e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1163517477
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f200c80fdc3f703203c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3ff3b3ce3f383f3f3380cec338c0e003b00ef0383ce
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1163517537
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x64fb1af8033c39f63914ac8073eec67b201cfbb2e854fb1aa800000000600a838000180720e00006010a50e7d8e4
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x53900000e080007635bb101500000e081747635ba90150000e6754e4000399df390000e6751747635ba9
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45d039f55180cf0e7bcba05d039f55180000e7b616000a00010394a7000040e679c00010390a50e7bcba
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x679c01cf68c0028073da3529c01cf68c0060073f6e033c000dd3800bcfb1456ba2f3ec515ae850073576
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803492174) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4184371889026) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7d00e73ec40018000), (unpackWindows 15 3 5 0x67ae8b8017679ca538006214aba148ba017479c8539002a00028000), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803492174) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4184371889026) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 1163517557
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800fd303f40ffd0cff03ffc000c03030cc0c000f1
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303f3803f30cfcc00ce03fc8000e0c03803ce
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 1163517577
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c40fdc3f4ffcfff0cfc00c0c30f3f00f1
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3cf38fce0fcc0cec33800ecfc8ff230383ce
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 5067517217
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0fd00cb0f100c0c3003c40fd
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f330380ce0f3b3f3
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 11467517217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40f1c3c40fdf3c0ff000c0c3033c3ff0
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff3ccc8f323ff70320cc8c0e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 17867517217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038032c0c800ec3c40fd00c0c3003c70fd
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ffcf38fcec338cce0f383f3
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 21707517217
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9498000103a926000040e93100000e0a4c4000379d01500000e08002800040e0001158ca04000462b1800000000ca05883800018000000000600a8380001800000f8ac600054000379d
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25290df1946a4a437c6519149006f94694a401be51a929006f9462a2801be51a529000363ea4a4000d8f80543e31a2e000b18ad0380540df1a2e015118c68b9149000363e
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736277518) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2806f8a3949801be28c0000df1597452518c6518a8a4631946000118c565ca8a3e3194694a518c651a9293e319462a2837c651a5293e319464524f8c651a9294631946
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8a46318cb015118c634e92946318cb2a28f8c632e52946318cb452518c632e5293e318cba4a4f8c632e9290df18b3000b18c628e5290df18b3452437c62cd1493e318cb
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2827699550371) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187841513798) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62f8c46f8806f8c56f8ac0018000), (unpackWindows 10 3 5 0xa8a2292a4a5294a9264a4c931002a00028000), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736277518) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2827699550371) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187841513798) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 22987517217
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38032c0c8ffdc3f43fdcff7ffd
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38cce30380cec33bcce
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 395845297
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300cc0ef3c7032f0380f1c3c400c00c3030c030cf1
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 395909337
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030c30c3000f10f0c0c00c000c03030030c0cc0c
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30f3c03ccc0c30c30c0383c0e330c8033230ccb3003
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 395917337
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd33030c30c003c43c30000c03030030c0c00c
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3cf00c0303ccc0c3c0e330c8c3320c03b3003
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 395973337
noncomputable def c1172tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82aefabeaa20a83eafaa8baa0fabeaa0aabbeafaa801540022470002beafaa8000000006000003eaf18000012abc600aa83eafaa8
noncomputable def c1172tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82a00c4aaa2eabcaafaa8000a044aaa0aa80312aa8baa12abeaa0aabcaafaa8000b2abeaa0aa84aafaa882a12abeaa20abcaafaa8
noncomputable def c1172tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207198341800) c1172tlll c1172tllr
noncomputable def c1172tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15557d6f0400055e3281000157d5e540002255795541400624d157500189342aae0c4aaa20ab8312aa8baae0c4aaa00000003281
noncomputable def c1172tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x150562557dd541557d5f7557555f57dd01558955f755756255bc155d557d6f040556255bc154158956f0405555f57dd
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444541324225) c1172tlrl c1172tlrr
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206196308648) c1172tll c1172tlr
noncomputable def c1172trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55d489560f957555f583e015489560f9505225583e000b2abd43805555f583e01540000e08002800050e000afabd43950555f583e
noncomputable def c1172trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaabbeaf5562aa0fabd55a0a83eaf556baa0fabd55950500186ca541589560f9575625583e54140021b2957500186ca
noncomputable def c1172trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22920124478) c1172trll c1172trlr
noncomputable def c1172trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa0044955aeabcaaf5562aa0044955a0a80112556baa12abd558aabcaaf556baaefabd558aa84aaf55682a12abd55a0abcaaf556
noncomputable def c1172trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea68000c632a8e000100e0a68000c23829a000318e0ab831255682a00c4955aea803125562aae0c4955aeab8312556
noncomputable def c1172trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732295144790) c1172trrl c1172trrr
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125666134) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474619070429) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc625544ab57d41890112955efabc0040000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c1172t⟩
theorem c1172tlll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlll.values = true := by
  decide +kernel
theorem c1172tllr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tllr.values = true := by
  decide +kernel
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207198341800) c1172tlll c1172tllr (by decide +kernel) c1172tlll_closed c1172tllr_closed
theorem c1172tlrl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlrl.values = true := by
  decide +kernel
theorem c1172tlrr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlrr.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444541324225) c1172tlrl c1172tlrr (by decide +kernel) c1172tlrl_closed c1172tlrr_closed
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206196308648) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trll.values = true := by
  decide +kernel
theorem c1172trlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trlr.values = true := by
  decide +kernel
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22920124478) c1172trll c1172trlr (by decide +kernel) c1172trll_closed c1172trlr_closed
theorem c1172trrl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trrl.values = true := by
  decide +kernel
theorem c1172trrr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trrr.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732295144790) c1172trrl c1172trrr (by decide +kernel) c1172trrl_closed c1172trrr_closed
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125666134) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474619070429) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 395981337
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0300f1c3c7c3000c303030c000c
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7ff10fc73f13fc40fd
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e003b00e3038032cff4ffdfff7032
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cfceff383cec338ccef33b3ce
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 395893357
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400310c0c4300c000c0000c30030f00c
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00f30033c00cf0320c034c0320c0c8300e
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 395981357
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c703130c7c313033c0c00c000cc030031
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d30f7c3d3fc7ff1f3c43f1cfc403d
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b03230cbc323ff7ffdf3f43fdcff4032
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3ce3f3bfce333bccef0380cec3383ce
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 395845397
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030c03800030c00c00f1000c0000c30030c032
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 395917437
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c03f30cfcc330f0cf0c03330000c33030030c33330
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd33cf000f130334cc3ccffc0c03c030f0c33c
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300333cc8300e0f038cc3230f34cfcd300c8c332
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3cc30f3cc3ccf0c3f0300c0c3303ccc0f3f03
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 395973437
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c33f3ff000f303c0fc33f000c0c30f0c0ff0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 395981437
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703c00c0c3000f00f1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033038ccef33b03203f70fd00cb00e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 395853537
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc43fcc0f00fcc3f33fc
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038fcdffc43cdcf37fcd
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 395861537
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1fff003103c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323f37fcd00cb0cd0f3400d3fc7ff103373cd
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380cec038c0ec3383ce
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 395869537
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf000f30f000c00f033c303c
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce300f0ce30380ce333b032003bfcdcf34fcd00cb00e
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 395917537
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd330f0cf3c003c43cf0000c00c300c3c0c03c
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cf00c0f03cfc0c3c0e330c8cf320c03b3003
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 395933537
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff00f1c3c73fc33f3cfc0ff0ffc
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038032c0c800ecff4ffd3fc7ff10ff7ffd
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 395941537
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1fff3c3103c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc323ff7ffd00cbcfd0ff7c3d3fc7ff133f73fd
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380cec038c0ec3383ce
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 395949537
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf000f30f000c00f033c303c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce300f00e3038ccefff40320ff73fd3ff7032
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 395973537
noncomputable def c1187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcc0f03fccff3ffc
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c1187tll c1187tlr
noncomputable def c1187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cf38fceff3bcce033b0ce33383ce
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tll.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tlr.values = true := by
  decide +kernel
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trl.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187trr.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 395981537
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c0f3cf000f30f000c00f033c00f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc033f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 395845557
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e300fcf1c0c8c0e03c70f100c003cc0f0cf1
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 11915845577
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c03c0003cc00c000f300c830f2000c0c03c003c4300e
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
