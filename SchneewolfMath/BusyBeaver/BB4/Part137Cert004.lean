import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c139M : Machine 4 := unpackMachine4 7685435437
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x754a0000c94c1d529f663253095c93e33e3400075633d07ca095c90033e34028934f8cf8d0152890000090c54a2633d03490754a000003000000000000c00a2490000030000001f65c0c0001d50cf41f28
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x92570cf8cf252495e33e33c94000065c0c40154a2507d9263000000000c40154a2400033c94001a0034d3800006998d34e0092578cf4097c1d52907d98dc092570cf4097c0076800034e0001da7d98d380
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 178435440236388) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d57d970a0e0001c0003544800004d3807020000000c41c08000070310702007540000283800000d34e0690000234d381a400073d07d95500755f66380a552898cf8cf350001c00d381a400076634e069
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d528f8cf409ca2493e33d05f0001e34d35608000041f65c1f1d52800cf409c000700381a560001d98e0695801d50034ca4e0000034e0687800008d381a1e0075598d3293800070d34d582
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31771907346) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339719209) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1f6638cf8c33e33d07df65c41f6598d38d34c34d30034e33d00cf40f8cf0033d97030000c0000), (unpackWindows 7 3 6 0x925700754754a54a24a2490001c0000), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 178435440236388) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31771907346) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339719209) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 14085435437
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53ea000da9400000032019a92000da9407b00038e07bde000ead0f3500034c4002c01c63826a78003ab453ea0001231efa800048c3cd40000600000000018052520000601f5480001809a9200012314f78003ab4
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7806d7d79a9e01b5f5d4f7806d7d7000e38c67880798071546000e01e2d38f35006d7a7000e000e648000463838201e600014380000e31c5901e6000f0a40038071c5900000190e080000e38b1e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128827397797) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1efaa9f501e6f7bd4f7cd4f3cd535240038000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128827397797) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 15365435437
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a9e000ead66ad8003ad50000000c8066a480036a501e6000f0a4f3500034c401ec000e380f3500001800000000060149480001809a92000123000b00718e0
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3cd401d76fcf350075def000e01e2d380038e319e23cd401b5e9c0038003992000038e2c780004638382000038c7164000006438201e600014380798071546
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939990105) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 5 3 5 0xf33cd535240038000), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939990105) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 20485435437
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1724d0033e34434d8c00035cf235c90033e34424d8c00035cf001d50cf45f285c98c00035cf0a3630000d73c2635c0000243000007d97430054a240000243235c9000003000000000000c00a249000003001d52800000c00d8d70000090c
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x54a3433d13630934d0cf44d8c1d52833d13630001a0034d3808d72433d13631724d0cf44d8c2a35c33d125f152a33d17d7641d52917d98dd0d34d0033e34424d3400cf8d10a34d0033e3441d5280003253001da0000d380
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372240523977540) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d0c41c0800004d3807020000034d381a400073d17d9550001c00d381a40000003107023635c00033c9498d70000cf252a35c00033c94000065d0c40134d3433d1363000000000c40154a2400033c9401d50000e029
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x28d8c00cf457cd3630033d15f54a8c00cf457c754a0033d1275c98c00cf457c93630033d15f0001c34d3560801d50034ca4e0001c00e06958000765d0d51200755f65d283800070000d5120000034e06878000045f65d1f
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2014339664398) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 179551325146508) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x3d17df65d45f6434d30034c33d10033d97430000c0000), (unpackWindows 19 3 6 0xd36328d8c936354a8d72633635ca8d72635c01d534d34a34d24d35528d5c934754a8d72552890001c0000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372240523977540) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2014339664398) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 179551325146508) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 21765435437
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13ba806ddbcdd76f6bead26a4806ddbcdd7636bead375d8003ab4527636bead149dbdafab4aeea00012326a4800048c4eea000123375480001800000000060149480001803cd4000060149d8003ab4
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bba80036a59a92000da953ba80036a5002cd7c638007b3daf8e0002c01c6380000000320101ec000e380f350daf4c43cd4f6bd312bbab5eddbc9a92d7b76f13bab5eddbc3cd4000d31007b0daf8e0
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005001162172) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x79800050e00000190e0800046383824eeaf6bdbb6bba8daf6ed9a92f6bdbb6bbabdaf6ed9a9236bdbb40000e31c590000f8c71640038071c5901e636bf0a4079bdafc29000ed7c71653ba8daf6ed
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5276d7b5f5f75db5ed7d7527601b5f5cf35006d7a73cd4d7b5e9f75d806d7d7000e38c67880038078b4e000ed7e2d380798071546000038e2c780003e38b1e01e6d7c5518003be319e2
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538834) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923305) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f188e316be201c5ed78daf6bda01b40018000), (unpackWindows 9 3 5 0x6ebb52775dd53ba80f33cd535240038000), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005001162172) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538834) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923305) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 23045435437
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef8000ead37ca800048c9ef8000ead0f350000180000000006014948000180e55200006026a4800048c
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x38c71640798003c29000e01c71666a480036a501ec000e38000b00718e00000000c8077ca80036a5
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019243716) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef601b78f8f3d806de3e9ef601b78f80000e38b1e000118e0e08079800050e000e000e6480798dafdaa
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef801b5f5cf35006d7a79ef801b5f5e7bd8dafdf2000e01e2d380038e319e23cf636bf7cb7bd8dafdf2
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e201b40018000), (unpackWindows 11 3 5 0x1bdf27be6f7b9ef679ef7ca80f33cd535240038000), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019243716) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 133315457
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b9600018340798003b39000038c6d4400a00718d85b100000804f3700035c400000000600f37000018001e8000e3600000003201
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769cb6000040372d800132880798071746000e01da9396cc8000992000e000e648000463638266660000e08000006438201e60001c380000e36a1e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb66599980f33cdce5b26e5e66799ce739c0038000), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 197315457
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72d8000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e620e0000e096c4000038200000190e080038003992
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72d9372d6c4310741ce739c0038000), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 261315457
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72d8000100d08400004036210000100d6c4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b26e5ad88621084200038000), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 517315457
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e0b673800038201e6000f0e40038071c59000038c716400b00718e00000000c804f3700035c400000000600f37000018001ec000e3826e5800060d
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6789cb600004039b960022ac80798071746000e01e2d380038003992000038e2c7800046383825d760000e08000006438201e60001c39cba8000da2
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3003121664898) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x175db97501e679ba6e5d767d9ce739c0038000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3003121664898) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 837315457
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72d8000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e624e0000e096c4800038200000190e080038003992
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72d9372d6c4b12749ce739c0038000), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 901315457
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800060d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72d8000120d29480004836252000120d6c4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b26e5ad89625294a40038000), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1157315457
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc00739e801f0000e7a1cbc00039e8aba001ce7a0f5700035cc00000000600f5700001805dfc0000603b5700035cc
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ee000f5e6ae58073d61000039cf587b570e73d41ab96000183407a8003d393d5c39cf5040038073d61
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ace7aeba3d5c39ea0bbb570e7a82eab960026ec80000e7ac1e000139e8e0807a800070e000e000ea49cbb8000f26
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72d8000120cf5e8e73aeaed7a39cebaaae5807ac5e01ea01cdd3abda807374e000e01eb1580038e73aea
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013672939194) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x3b5e9ebd72ef5ed407af6ae3d5d572c0038000), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013672939194) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 7685355457
noncomputable def c152tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c00c30c30c0f030000c30030f00c3f030
noncomputable def c152tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc00f30c3cc0c330ff0c00330c0cc3c330
noncomputable def c152tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64560) c152tllll c152tlllr
noncomputable def c152tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc30ff033fc3c3f0c0fc0c3f003fc3ccf0c33c0ccf0f03c000f0c03c0c0f0033c003f0
noncomputable def c152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c152tlll c152tllr
noncomputable def c152tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3c33cf3cf0fc3c030f3cc3c0f0f3fc3c
noncomputable def c152tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0733013cc073c01f0ff3cffccc0043301
noncomputable def c152tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c152tlrll c152tlrlr
noncomputable def c152tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f07fcc100f073cc1f33043cc13f307f0c1cc304f0c1003073f013fc07ff01f03040cc1
noncomputable def c152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c152tlrl c152tlrr
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c152tll c152tlr
noncomputable def c152trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff043fc1cff040fc1ccf04f3c1fcf07cfc1
noncomputable def c152trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33730cd3c3373f0dcc0373c0dccc3430cd
noncomputable def c152trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c152trlll c152trllr
noncomputable def c152trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcbf3f20ffcbfcf2fc3c83cf20cfcbff3203cc8ff323cccb33cdcff340332fccc830f2
noncomputable def c152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c152trll c152trlr
noncomputable def c152trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3bcf0e0fc3bf30e0cc38f30e03c38030e3f03bfc0ef3038f00efc0380c0e0f03bc30e
noncomputable def c152trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c3cf30ffcc3fc30ff303c030f0cc3fffcefcf38ffceff338f0cefc338fcce3cf3bc00f
noncomputable def c152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c152trrl c152trrr
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c152t⟩
theorem c152tllll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllll.values = true := by
  decide +kernel
theorem c152tlllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlllr.values = true := by
  decide +kernel
theorem c152tlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64560) c152tllll c152tlllr (by decide +kernel) c152tllll_closed c152tlllr_closed
theorem c152tllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllr.values = true := by
  decide +kernel
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c152tlll c152tllr (by decide +kernel) c152tlll_closed c152tllr_closed
theorem c152tlrll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrll.values = true := by
  decide +kernel
theorem c152tlrlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrlr.values = true := by
  decide +kernel
theorem c152tlrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c152tlrll c152tlrlr (by decide +kernel) c152tlrll_closed c152tlrlr_closed
theorem c152tlrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrr.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c152tlrl c152tlrr (by decide +kernel) c152tlrl_closed c152tlrr_closed
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlll.values = true := by
  decide +kernel
theorem c152trllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trllr.values = true := by
  decide +kernel
theorem c152trll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c152trlll c152trllr (by decide +kernel) c152trlll_closed c152trllr_closed
theorem c152trlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlr.values = true := by
  decide +kernel
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c152trll c152trlr (by decide +kernel) c152trll_closed c152trlr_closed
theorem c152trrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrl.values = true := by
  decide +kernel
theorem c152trrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrr.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c152trrl c152trrr (by decide +kernel) c152trrl_closed c152trrr_closed
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8965355457
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc000733ccfc303cc3f00f0c3c033000c3030ccc03f0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d3c34fc10f073c1ff070c13304f013007c010307cc1
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0323f3403230cb332
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3c00ff33bfcec03f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 20485355457
noncomputable def c154tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c0cc3c330c3cc30c30000c30030f00c3cc30
noncomputable def c154tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00cf0c33c0f0f0c03c0c0f0f03c3f0f0
noncomputable def c154tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c154tllll c154tlllr
noncomputable def c154tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc3c3f003fc303f03f3c3fcf000fc0c3f0
noncomputable def c154tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f000fcf03f3c33cf3fc3c03cf30f3cf3c
noncomputable def c154tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c154tllrl c154tllrr
noncomputable def c154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c154tlll c154tllr
noncomputable def c154tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33001ff3f3c3fcf3ff03cfcfc3f00cfcf33f0fcfc
noncomputable def c154tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3304f0c1fc307c0c1ccc073f010030730c1
noncomputable def c154tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c154tlrll c154tlrlr
noncomputable def c154tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf07c3c13f307fcc100f0433c1
noncomputable def c154tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c034300dcc034ffc1f3f043fc1cff07ffc1
noncomputable def c154tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c154tlrrl c154tlrrr
noncomputable def c154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c154tlrl c154tlrr
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c154tll c154tlr
noncomputable def c154trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0dccc34f30dfcc37fc0d0f0373c0d3f034330d
noncomputable def c154trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf373ccd3fc37ff0dcc33433cd
noncomputable def c154trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c154trlll c154trllr
noncomputable def c154trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff320c3c80f3200cc8f332fccc8ff32
noncomputable def c154trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03bc00e3c0383ff2ff3c833f2fcfcbfff2
noncomputable def c154trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c154trlrl c154trlrr
noncomputable def c154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c154trll c154trlr
noncomputable def c154trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3bf30e03c38330e3f03bfc0ef0c38f30e
noncomputable def c154trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3bfcce3cf3bf0ce3fc3bff0e3c338fcce
noncomputable def c154trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c154trrll c154trrlr
noncomputable def c154trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30fff03f030fc303ffff38003ff00fcf03f
noncomputable def c154trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfc0f3f3f0fffc3ff0cffcf3f
noncomputable def c154trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c154trrrl c154trrrr
noncomputable def c154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c154trrl c154trrr
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c154t⟩
theorem c154tllll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllll.values = true := by
  decide +kernel
theorem c154tlllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlllr.values = true := by
  decide +kernel
theorem c154tlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c154tllll c154tlllr (by decide +kernel) c154tllll_closed c154tlllr_closed
theorem c154tllrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllrl.values = true := by
  decide +kernel
theorem c154tllrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllrr.values = true := by
  decide +kernel
theorem c154tllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c154tllrl c154tllrr (by decide +kernel) c154tllrl_closed c154tllrr_closed
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c154tlll c154tllr (by decide +kernel) c154tlll_closed c154tllr_closed
theorem c154tlrll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrll.values = true := by
  decide +kernel
theorem c154tlrlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrlr.values = true := by
  decide +kernel
theorem c154tlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c154tlrll c154tlrlr (by decide +kernel) c154tlrll_closed c154tlrlr_closed
theorem c154tlrrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrrl.values = true := by
  decide +kernel
theorem c154tlrrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrrr.values = true := by
  decide +kernel
theorem c154tlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c154tlrrl c154tlrrr (by decide +kernel) c154tlrrl_closed c154tlrrr_closed
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c154tlrl c154tlrr (by decide +kernel) c154tlrl_closed c154tlrr_closed
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlll.values = true := by
  decide +kernel
theorem c154trllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trllr.values = true := by
  decide +kernel
theorem c154trll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c154trlll c154trllr (by decide +kernel) c154trlll_closed c154trllr_closed
theorem c154trlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlrl.values = true := by
  decide +kernel
theorem c154trlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlrr.values = true := by
  decide +kernel
theorem c154trlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c154trlrl c154trlrr (by decide +kernel) c154trlrl_closed c154trlrr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c154trll c154trlr (by decide +kernel) c154trll_closed c154trlr_closed
theorem c154trrll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrll.values = true := by
  decide +kernel
theorem c154trrlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrlr.values = true := by
  decide +kernel
theorem c154trrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c154trrll c154trrlr (by decide +kernel) c154trrll_closed c154trrlr_closed
theorem c154trrrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrrl.values = true := by
  decide +kernel
theorem c154trrrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrrr.values = true := by
  decide +kernel
theorem c154trrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c154trrrl c154trrrr (by decide +kernel) c154trrrl_closed c154trrrr_closed
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c154trrl c154trrr (by decide +kernel) c154trrl_closed c154trrr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 21765355457
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cc3f03f0cfc303cccc00f000c30300cc30f0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130343c1cf04fc1c304cc13004f010307cc1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff20038cf2f3c8ff2ccc8f323334fcd0ccbf32
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfffce00ff03f3c3bf0ef03830ecc3bcce
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 69395457
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3001ce7a007c00039e8aba001ce7a0f5700035cc000000006016d400001803d5c0000603b5700035cc
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf587b570e73d41ab9601cf56407a8003d390000000c806ae5800068d72da000fc84f570e73d41
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974342793720) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab9601facd8f570e7a82eed5c39ea0b80038003a9200000190e080004e7a38201ea0001c380000e7ac1e
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72da000100cf5e8e73aeaed7a39ceba8003807ac56af6b39ebae807a807374eaf6a01cdd380038e73aea
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965635770) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15154529) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x3b5e9ebdaf6a03d7b571eae72db572c0038000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974342793720) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965635770) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15154529) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 133395457
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xe73800038299ce0000e080038071b519b960001a340798003b39000038c6d4400a00718d85b500000804f3700035c400000000600f37000018001e8000e3600000003201
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c6769cb6800040372da00132880798071746000e01da9396dc8000992000e000e64800046363826e660000e08000006438201e60001c380000e36a1e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3518517740418) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb6e5b9980f33cdce5b66e5e66799ce739c0038000), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3518517740418) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 197395457
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72da000100c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a0e0000e096d4000038200000190e080038003992
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1130515923842) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72db372d6d4350741ce739c0038000), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1130515923842) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 261395457
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72da000100d08400004036a10000100d6d4000040301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b66e5ada86a1084200038000), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 453395457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26e5801aad5000e01c71666e5800068d9b960022ad40798003c3901ec000e38000b00718e000000000600f3700001803cdc000d7100000003201
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cba8000d2372ea00035ac0038078b4e000e38c6789cb68000403000e000e6480000e38b1e00000190e08000463838201e60001c380798071746
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 5 3 5 0xf33cdd372c0038000), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 773395457
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed5d0002739e8ab976000139e800018000739e83d5d0002739e801eae000035ccaf6ae000135cc000000000018001eae0000018072dbe00000990000f8000039e8
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe73d613d5cb00273d59ed5cb00273d590000700073d6101eae04e73d41af6ae04e73d4100000000032013d5cb0000068d000f500003d39ed5cb000006cd
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2020528709698049) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed5cb0027ab3601eae04e7a82eaf6ae04e7a82e3d5cb0027ab360000700003a920000000e7ac1e0000000064382000001ce7a382000f50000070eab96d00004f26
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xab96d000004830000700e73aea01ebd04e73aeaaf6bd04e73aea3d7b50027374eed7b50027374e3d7b59ce7aebaed7b59ce7aeba000f50007374e000070007ac56
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1054899416762) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3018627569761657) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x4e7300e730027300073000130000300000), (unpackWindows 12 4 5 0xaf6bd01ebded7b53d7b5000f5af6ae01eaeab96ded5cb3d5cb0000700000), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2020528709698049) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 3) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 3) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1054899416762) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 3) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3018627569761657) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 837395457
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5139ce0000e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e319da72da000120c0000e36a1e01e601c5d180038076a4e000118d8e08079800070e6a4e0000e096d4800038200000190e080038003992
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267954877314) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72db372d6d4b52749ce739c0038000), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267954877314) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 901395457
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe31b5100000190e0a6e5800068d01e6000ece40038071b5101e8000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72da000120d29480004836a52000120d6d4800048301e601c5d180038076a4e01e60001c380038003992000038da8780038e319da
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 9 3 5 0xf33cdce5b66e5ada96a5294a40038000), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1029395457
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d6a0003696b5a8000da59b960001a36b5a8009aec0000000c805cba8000da572ea0026bb007b00038e0002c01c63826e58009ab400000000600f3700001803cdc000d71175a8009aec
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175d8000483ad76000120c0038e319e201e601c5d180038078b4e72da000120c079800070e000e000e6480000064382000e01c71640000e31c59000118e0e080000e38b1e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32614923321) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 8 3 5 0xad6abad5cba80f33cdd372c0038000), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32614923321) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 7685435457
noncomputable def c165tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c0c0f0ffcc300f0f03c3f33003cc3c030000c300303ccc0ff30
noncomputable def c165tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cf3cf3fc3c03cf0cf00ff0c3fc0c3f000fc303f0f0fc0cff0
noncomputable def c165tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c165tlll c165tllr
noncomputable def c165tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c307f0c100307c0c1cc307c3fcf3ff3c0fc3fcf3ff3cf33f33001
noncomputable def c165tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff07ffc1f3f043fc1cff04f3c1fcf0433c1cf307c3c1ccf040fc1
noncomputable def c165tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c165tlrl c165tlrr
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c165tll c165tlr
noncomputable def c165trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccbf332ccff73ffd00ccb3cfd3f3f730fdcccf73f3d0f3f7fcfd
noncomputable def c165trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0038f00efcfc83ff2fffc83cf2ff3c830f23fccbff32fc3c833f2
noncomputable def c165trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c165trll c165trlr
noncomputable def c165trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc338fcce3fc3bff0e3c3380f0ef3c38f30ef0c38330efcc383f0e
noncomputable def c165trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3fcfcff0f3c33cf3cf3fc0cff333cffce3cf3bf3cefff3803cf
noncomputable def c165trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c165trrl c165trrr
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x3f3c3f00), c165t⟩
theorem c165tlll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlll.values = true := by
  decide +kernel
theorem c165tllr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tllr.values = true := by
  decide +kernel
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c165tlll c165tllr (by decide +kernel) c165tlll_closed c165tllr_closed
theorem c165tlrl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlrl.values = true := by
  decide +kernel
theorem c165tlrr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlrr.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c165tlrl c165tlrr (by decide +kernel) c165tlrl_closed c165tlrr_closed
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trll.values = true := by
  decide +kernel
theorem c165trlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trlr.values = true := by
  decide +kernel
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c165trll c165trlr (by decide +kernel) c165trll_closed c165trlr_closed
theorem c165trrl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trrl.values = true := by
  decide +kernel
theorem c165trrr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trrr.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c165trrl c165trrr (by decide +kernel) c165trrl_closed c165trrr_closed
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 8965435457
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc300733ccfc303cc3f00f0c3c033000c3030ccc03f0
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf4fc10f073c1ff070c13307f01cc04f010307cc1
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf23ccbf32f3cbc320ccb0323ff403230cb332
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cff33bfcec33f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
