import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c1414M : Machine 4 := unpackMachine4 5107989207
noncomputable def c1414tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 12 0x31367001276b5c1a4d9c0049dad70000029353571440c4db24d4d5c5486936c9353571520005480001574a822fe562a30e43400000d8a8c3446000000000000100000000004a134389b67300005582620c7958a8c390d0
noncomputable def c1414tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x238afb67eb10018c1366ea6b8400000a6ae21a150000051868888640000a00aba5e9194d1c0926cdd64000000000020a017f05e55c57db6023c1795715f6d800c61c0926cdd640000002509a0a01
noncomputable def c1414tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 305206573100416) c1414tlll c1414tllr
noncomputable def c1414tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x25349aa6ae2a3653136c802ac2ce643189a24ed6b33994d26893b5acce43189aa6ae2a3650045fd187220ca5fc18f461c883298f29a1366ea6b848bf838afb68ef1831e0e2beda3bc63c18f461c88329
noncomputable def c1414tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x238a8c3588a30e3200124d9a9a6ceb8000093a4e0000700002509780000a004a1486a00002800000502ace64c000002a265f38f000000300acce3c000000c020000055c43430082a454000002a26
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 118460420883264409) c1414tlrl c1414tlrr
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 143172377687792353) c1414tll c1414tlr
noncomputable def c1414trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 12 0x7f29a55c5461cda3ca6957151873622fe0e2a30de48a0c7838a8c379220018c55c5461cd80055e000159cea0c6268926ce73a9fc18f5715f94da9b66c80005673080117f5715f94da8f063d5c57e536a5349a249b39cea
noncomputable def c1414trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x5140000012030000000125c705dfca684d4d5718a8f29a135355c62a71e0c000001203001620926a6adba6d9a4249a9ab6e82f3029ab8afd18c4db20049dcd5a6936c8012773568006304d4d5718a
noncomputable def c1414trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 39067891901054790) c1414trll c1414trlr
noncomputable def c1414trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0xa4d4db88bf3136700124ee33c2af9c00493527bb366700124d49ec005480000954870abe7000000f15ecd99c000003c57b338f000024986c0000a000092e2b0000329ab88c0de6d9cc000094c77
noncomputable def c1414trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x8bf94a6ae2697f831e529ab89a5fe53470249a9c9573136c93536e959da4db24d4dba567001578926a6dcee6d9b2249a9b73b0045655c547043dfc17957151c10f8f05e55c547043c31870249a9c957
noncomputable def c1414trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 118458908952213711) c1414trrl c1414trrr
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 107210904923874843) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 118092496702236326) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 7 0xa6ae2ab8af935356ae2a38a8c3124d98926a4009420049d0000a80124c0001200000), (unpackWindows 33 3 7 0x136ce69b66cb49b64c4db366cce69367189b382af9d29a4d0c626c18f288bf951e0c77f063c18f048bf82008bf8f05e3f82f25347018c388f29a3f94d00055e008ac00152599c797ce3c00318000088000180000a00000), c1414t⟩
theorem c1414tlll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlll.values = true := by
  decide +kernel
theorem c1414tllr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tllr.values = true := by
  decide +kernel
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 305206573100416) c1414tlll c1414tllr (by decide +kernel) c1414tlll_closed c1414tllr_closed
theorem c1414tlrl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlrl.values = true := by
  decide +kernel
theorem c1414tlrr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlrr.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 118460420883264409) c1414tlrl c1414tlrr (by decide +kernel) c1414tlrl_closed c1414tlrr_closed
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 143172377687792353) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trll.values = true := by
  decide +kernel
theorem c1414trlr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trlr.values = true := by
  decide +kernel
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 39067891901054790) c1414trll c1414trlr (by decide +kernel) c1414trll_closed c1414trlr_closed
theorem c1414trrl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trrl.values = true := by
  decide +kernel
theorem c1414trrr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trrr.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 118458908952213711) c1414trrl c1414trrr (by decide +kernel) c1414trrl_closed c1414trrr_closed
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 107210904923874843) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 118092496702236326) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 5111093207
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3008f0203f83f1000030000c43cd
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f33ffb033cccccf3
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 5111173207
noncomputable def c1416tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c8cae0b820721cb82e0832872e0b8202a32b82e080002ae0b820000000004000002e0b10000007aac400a872e0b820
noncomputable def c1416tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x416228172327aae08328c9eab82000000008a072871eab820000a7aae080a871eab820721c7aae080a8c9eab820
noncomputable def c1416tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3473737300000) c1416tlll c1416tllr
noncomputable def c1416tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11945570cb9465105c32e40545570cb9439155c32e40544170cb9000105c16540005570595000003df2c50e44170cb9
noncomputable def c1416tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x465155c179405455705e5439155c17950e441705e5439003d72e519400f5cb9015105c179519441705e5
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549585081) c1416tlrl c1416tlrr
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89531009) c1416tll c1416tlr
noncomputable def c1416trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32872e0b442000a7aad028a872e0b442721cb82d108002800040a015003d57950e400f55e5465003d5794002ae0b40a
noncomputable def c1416trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x60007bce2a327aad109c8c9eab442ca327aad109c871eab4427232b82d10b28cae0b4422a1c7aad10b2871eab442
noncomputable def c1416trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724958229570) c1416trll c1416trlr
noncomputable def c1416trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280079a30032001eb780540000383000003cd85dc8c8007ad6721c001eb5b2870007ad62a32001eb5b28c8007ad6
noncomputable def c1416trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x465003d5cbc05400f572f439003d5cbd0e4557072f439105c1cbd194417072f015155c1cbd194557072f
noncomputable def c1416trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22617196335) c1416trrl c1416trrr
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723433585366) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005029) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d6ab841703d56b82c0038000), (unpackWindows 11 3 5 0x19465c8c9519ca1ce438a872328439002a00028000), c1416t⟩
theorem c1416tlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlll.values = true := by
  decide +kernel
theorem c1416tllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllr.values = true := by
  decide +kernel
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3473737300000) c1416tlll c1416tllr (by decide +kernel) c1416tlll_closed c1416tllr_closed
theorem c1416tlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrl.values = true := by
  decide +kernel
theorem c1416tlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrr.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549585081) c1416tlrl c1416tlrr (by decide +kernel) c1416tlrl_closed c1416tlrr_closed
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89531009) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trll.values = true := by
  decide +kernel
theorem c1416trlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlr.values = true := by
  decide +kernel
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724958229570) c1416trll c1416trlr (by decide +kernel) c1416trll_closed c1416trlr_closed
theorem c1416trrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrl.values = true := by
  decide +kernel
theorem c1416trrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrr.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22617196335) c1416trrl c1416trrr (by decide +kernel) c1416trrl_closed c1416trrr_closed
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723433585366) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005029) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 8896645207
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cccf3cfccf02c0cc0310000300300b333
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 10176693247
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c4c0cf030031f00000c0003000300300c
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c34c0df03430dfcc400d0cc73313cc700d
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccfc2ff0b033fc08cc2300bc023c0bcc2
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcf00ff3cf3f33fcf30f
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 10176693367
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a8009d620154000120c0028137d4a00012838c08002800050a2d6a0003588002a6f2855016a0062ba40000002281000000004000005e5071400009bc8a040028138ae9
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x174002717cb5a8009beb000a0026eac0035e506bb016a04de55c000013791700012836e6c00036e9483000094a520c0005d29483000106dd20cb5d0000c27
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979901998211) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20db81374de57942506b6e9ba5294a40048000), (unpackWindows 4 3 5 0x2d6a02d40028000), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979901998211) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 10176693447
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c7c310cc7c3c000003c30f0031
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308f02fc08c020c34f0dfc37c02
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccf3f3cf3333f0bfc2c0cf0f3
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 10176693567
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa04eafc4002a73285d000bfcca17405b801abf100009cc8a04000573228100000000400000665079400000008a040004a0cb99
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2deffccb9a8b7b8000e6a016e00279a8b7ba732e6a002f99438c80028139e4a000b2aeafc40004a0f302000a0001428002cab9e4a
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24669170673) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdf99fe7f2c17e2732ac305f9fccab0ef7e0139fcb2df8000349c0028009cab0154000120ef7e0000483000004e645c003665063f
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2deffcff3ccb7b8009cf3002f99573ccb7ba73fcf3016f9fe657c05e0009d672df9fccb55c05b813995f00012ae657c05e6655d67
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789778214231) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24669150826) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1fcfd39fe7f9957204e732aff324e6599400048000), (unpackWindows 5 3 5 0x16f7016e005c0028000), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24669170673) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789778214231) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24669150826) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 10195909207
noncomputable def c1422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5980189e900017ab8a040029eae54d000b1ab9534000298228100000000400000394c10000000008a040001eae281
noncomputable def c1422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598007d62000a03d74e8002aaf5d3a2ce60003588002b94c40a0166e5627a4002aaf89e9000a000102800055ca616
noncomputable def c1422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672106985) c1422tll c1422tlr
noncomputable def c1422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273d1eae8ab2cf4000307c0028007aa3000ae55ea8c00000f57170166e55f58805400003839cf40000e0c0002af5717
noncomputable def c1422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ce75746bacb3d55cac5f2ce6001ebac05d0007c570151572aecc05980f574f0166e8d5d3c05d3957c57
noncomputable def c1422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696508270763) c1422trl c1422trr
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771439242594) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xe55d57aba3501eb57463571eae729957280038000), (unpackWindows 4 3 5 0x2ce602cc0028000), c1422t⟩
theorem c1422tll_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tll.values = true := by
  decide +kernel
theorem c1422tlr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tlr.values = true := by
  decide +kernel
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672106985) c1422tll c1422tlr (by decide +kernel) c1422tll_closed c1422tlr_closed
theorem c1422trl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trl.values = true := by
  decide +kernel
theorem c1422trr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422trr.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696508270763) c1422trl c1422trr (by decide +kernel) c1422trl_closed c1422trr_closed
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771439242594) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 10227909207
noncomputable def c1423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a801aaf100013bc1854002c198aa9000a9bc195400031e228100000000400000418f10000000008a0400026f0281
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483016b7833988b5a8000e6a016a00279a80005e0c79600017830c08002800050a000b063d4280028137e42
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672377585) c1423tll c1423tlr
noncomputable def c1423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x326f09b30001784ee6cb5e0000d27000a0026eac0004277483000094a520c0005d2948300013ba520c0000137817
noncomputable def c1423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b784efcc05e0009d5f2d6a0026fcc05a8137857000d3bc26ccb5e4ef09b3015578330fc002c277857
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781188008371) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2980170433667) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x84ee04def09cef04de1063ef064ee9ba5294a40048000), (unpackWindows 4 3 5 0x2d6a02d40028000), c1423t⟩
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tll.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlr.values = true := by
  decide +kernel
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672377585) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trl.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trr.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781188008371) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2980170433667) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 10176773367
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a8009d620154000120c0028137d4a000128b8c08002800050a2d6a0003588002a6f28d5016a0062ba40000002281000000004000005e5171400009bc8a040028138ae9
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x174002717cb5a8009beb000a0026eac0035e516bb016a04de55c0000137917000128b6e6c00036e9483000094a520c0005d29483000116dd20cb5d0000c27
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979901998211) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22db81374de57946516b6e9ba5294a40048000), (unpackWindows 4 3 5 0x2d6a02d40028000), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979901998211) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 10176773567
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7f328dd000bfcca37400027328dd000128b2e64002e654ba9000a9cca3740004a2228100009cc8a04000665179400000000400000665110000000008a040007f32895
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7b8000e6a016e00279a805bff32e52016e9ccb94817ba732e5205effccb948002e65150a002f99478c80004a2f302016e006afc4002813abf1000a00014280028139e4a
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3194309617) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7e67f9fcbbdf99fe7f2cb7e0139fcb0155fcca91c17e7f32a47bdf804e7f2c003665163f01549cca91cb7e0000d27bdf8000120c0000139917000a00272ac17e2732a47
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17bff3fcf32deffcff3ccb7ba73fcf3016e9cff3cc17ba73fcf3016ffcff3cc05e0009d6705ee00273cc00be7f995f016e04e657c002e7f995f016f9fe657cb7b8009cf3
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3088292191) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7f3f4e7f9fe409cff324e6599440048000), (unpackWindows 6 3 5 0xb7b82f7016e005c0028000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3194309617) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3088292191) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 10227989207
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59d5d09e9000ae5da6840029eae5cd000bdab97340002da228100000000400000396d10000000008a040001eae281
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x167572f568b399eaed422ce7dabb50800055cb696000a03e27a4002800040a000ae5b502800280f5d3a
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025074153) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cf5daba0bc0028007aa32cf47aba0bc00000f57170166001f58805400003839cf40000e0cb3d0000c1f
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ce7daf6bacb398007aeb2ce67af6bac059d7b574f9cf403d7aee73d57b5ebb016603d5d3c05d0007c57
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22638541623) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771349286242) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b5e9ebdaf6a03d7b571eae72db572c0038000), (unpackWindows 4 3 5 0x2ce602cc0028000), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025074153) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22638541623) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771349286242) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 11456645207
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cccf30fcc3020000031300b033
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15296645227
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ff00c7031000300c3330c02
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15296653247
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c700d0000ccc00c4c02
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15296661247
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c700d0000ccc00c4c02
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 15296677247
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34c02003700dc334fcc00c4c0c0000c003333031
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcff300fc0ff33cc3f3c0cc0f3c3cf3f3
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 15296693247
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf300c400d0000c00333300d
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 15296701247
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc02c0cfcf3c034c31f0c7ccc0000ccc00c4c02
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 15296709247
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cf00d0000ccc00c4c02
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15296717247
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcc3333cf0ff300b031c034ccc0000c0c00c7033
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 15296733247
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff300b03333cf03100f4ccc0000c0000c703d
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 15296741247
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc0230c703d00c40003333cccc0c7c02
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 15296749247
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c703d0000ccc00c4c02
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 15296757247
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcc3333cf0ff300b031c0f4ccc0000c0c00c7033
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 15296773247
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc73cc00c3303ccccc3000cc00000330000c3003cc0
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc30f3300fcc33f0c3083cc200cf4c33d0c008c033
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 15296789247
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803dc0f40310000c003333031
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 15296797247
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cf03d0000ccc00c4c02
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 15299845267
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4c020000ccc00c700e
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 15303045267
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4c020000ccc00c700e
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15306245267
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec338c02003b00e00c70310000ccc3f30002
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3f3cfccff303cf0f3cf38033c0cccf3
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 15319045267
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cf00ec0cfcf33008c31f0c7ccc0000ccc00c7c02
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 15322245267
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccc020000ccc00c700e
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15335045267
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30fffc0230c4c0200c40003333cccc0c703e
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 15338245267
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4c020000ccc00c703e
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 15357445267
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccc020000ccc00c703e
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 15296661287
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffccf3300b033c0ff0310034ccc0000c0000c700d
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 15296709287
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c02003700d0008fcc00c4c0c0000c003333031
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffcff3c0ff0ff33cc3f3c0cc0f3c3cf3f3
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 15296741287
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c4c3100f7ccc0000c003330031
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3f00b03333cf03f
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 15296789287
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803dc0f40310000c003333031
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 15296645327
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c080313008ccc000030c3f33033
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 15296709347
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330008c023c080310000ccc3f3030d
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcf3f33fcf0f30ccf33303cccf3
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 15296789347
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3008fcc00c403d3300fc00000c003c00ccc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff300fc33fc3cccf3030b033cccf3f3
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 15303045367
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0330c3b30e33cc0f130080310000cccc0c4c0e
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 15315845367
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f30c38c023c08fcc0000ccc00c7033
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 15319045367
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f30c38c023c08fcc0000ccc00c7033
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 15325445367
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf020c380310000ccc3f30c02
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcccf3cccc0f3c3cc3f3
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 15335045367
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf130080310000cccf333c31
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3cc3ff3fff0330cf8f3efcf8cf3
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 15296709387
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0200cc30d0008c023330fcc0000cc03f00031
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f33fcc33fc3cccf30ccf33303cc3f3
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 15296789387
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3008fcc00c403d3300fc00000c003c00ccc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff300fc33fc3cccf3030b033cccf3f3
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 15296661427
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034031c0c4cfc0003c00f0f3cfc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcf3300b03333cc3ff
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15296741427
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4031f0c4cfc0003c00f0f3cfc
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3300bc02c0cfcf3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 15296653447
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f00b033f3cfc0d30c7c31f3f0000c000cfc00c4c02
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15296661447
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccf3f3cf3ff300b031f037cfc0000cfc00c7033
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 15296677447
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffc0d300bcfc0000cfc00c7033
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 15296693447
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f00b033f3cfc0d00c7c3133f000030f3c3cf3f0c02
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 15296701447
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf30034c0d0000cfc00c7c0d
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 15296717447
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf334f0dfc34c0d00c400df034cfcf303fc03c000003003c00fc00ffc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fcf3f3fcc3f3cfcc03fc3cf33303cc0333008f02c0cccf3
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 15296733447
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0f403130f4cfc0003c00f3f0c02
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 15296741447
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff300bc31f0f7cfc0000cfc00c7c02
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 15296749447
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30fffc3d300bcfc0000cfc00c7c02
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 15296757447
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0c7c3d300bcfc0003c3c33f0031
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 15296773447
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cfc3d0000cfc00c4c02
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 15296797447
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300bc31f0f7cfc0003c3c33f0031
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffc0cccf3f3cfcff
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 15299845467
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f03b033f3ccc0230c7c31f3f0000c000cfc00c7c02
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 15303045467
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccf3f3cf3fff03b031300bcfc0000cfc00c7033
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 15306245467
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3380cec33b00e300800ef03800200c70313ff000033f3cfcfff3002
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffcf3c3cccf3c0cf3ceff3803303cc3f3
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 15309445467
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffcc02f03bcfc0000cfc00c7033
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 15315845467
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf3300bcfc00c7c3c0000c3c33f3c02
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 15322245467
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0e0038c0ef0380023008ffc0000cfc00c4f02
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ff33cc3f3cfcf33303cf033ff380330ccf0f3
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 15335045467
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff00bc31300bcfc0000cfc00c7c3e
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 15338245467
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffcc02f00bcfc0000cfc00c7c3e
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 15341445467
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c02f00bcfc0003c3c33f0031
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 15347845467
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccc020000cfc00c7c3e
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 15354245467
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2f0f8031300bc02f3f0ffc0000c3c33f3ffc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcf303fc3fffffb033f3f83fe3ff8cf3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 15357445467
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33cfcf3f3ffc3e300bc02f3f0000f0f0cfc00c7033
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 15296661487
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0370313037cfc0003c0033f0031
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3fc0cccf3f3cc3ff
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 15296741487
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7cfc0003c0033f0031
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3f00b03333cfc3f
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 15296709527
noncomputable def c1493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f33f3c303f03fc00000033c003f03303c
noncomputable def c1493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff333fc33ff003fc333f03cfccf3f0c3fc
noncomputable def c1493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c1493tll c1493tlr
noncomputable def c1493trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3fc2300cc0c0203cc40f0d0c00833c2
noncomputable def c1493trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc03ff30ffcc0ff033cc03f303fccccff
noncomputable def c1493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1493trl c1493trr
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1493t⟩
theorem c1493tll_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tll.values = true := by
  decide +kernel
theorem c1493tlr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tlr.values = true := by
  decide +kernel
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c1493tll c1493tlr (by decide +kernel) c1493tll_closed c1493tlr_closed
theorem c1493trl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trl.values = true := by
  decide +kernel
theorem c1493trr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493trr.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1493trl c1493trr (by decide +kernel) c1493trl_closed c1493trr_closed
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 15296789527
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffccfff0c3fccc3f003fcccff3303c303f00fc00000033c00ff0030fc
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff0c3cc0f3f00ffc33c20ff08300203cc40f3d03308c033
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 15296661547
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf300340cd0000cfc00c43cd
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 15296693547
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330080310f34cfc00003003ff0f02
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 15296709547
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ffc0cc0f333cc3cd3008ffc0000cfc00c4302
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 15296741547
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000cfcf3f3c31
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3cc3ff3fff033fff4c02f008cf3
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 15296773547
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff033fc00cf0333c003f000cc00f30030c0000033000cc3033cc0
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33103cc733fccfff00031cc3f03cfccccf33f3c0c3f33cfc
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3083cc230ff4cffd0c008c0fd333f40f3d00cf4c33d33cf403fd
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc0ff333fc03ff300fcc33f0ff08c0330c3cccf3f
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 15296789547
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03330083c233cc03103f4cfc0000c3c3ff03fd
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 15306245567
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33cc3f3c0cc3ce00cc0f300380023008ffc0000cfc00c40ce
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 15315845567
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf33c080313008cfc00003003ff03ce
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 15325445567
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf020f380310000cfc3ff0c02
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcccf3cccc0f3c3cc3f3
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 15338245567
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef00bc3e33f80310000cfcf3f0c02
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf33ffbffec0cfcf3
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 15354245567
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fff03303f83fe33cc0313008cfc0000c3c3ff03c2
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 16576653227
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4ccd000300c00c4c02
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 16576653247
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4ccd000300c00c4c02
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 16576653287
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00bfcd300bccd3034ccd3f34c3100c7031c330000c00300ccf33c31
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfff03ffff300fc3ffcfcfcf30fcf0f3c0cc0f333ccff3
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 16576653327
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc02c0cccf300c400d0000c00c030ccd
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 16576653347
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc02c0cfcf3f337c313334031000300c30c4c02
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 16576653367
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccccd000300c00c4c02
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 16576653387
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3008c0df034ccd00c4c310003000c033c31
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cfcf3c0ccc33f0cc0ff
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 16576653427
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0333334c0233cf031003703c0000c0000c700d
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 16576653447
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc023337ccdc0c4000c0f003130c7c02
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 16576653467
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc0c4ccd000303c00c4c02
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 16576653487
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd300bc313034ccd00c70310003000c0f0c31
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cc0ffc0ccc3333cf0ff
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 16576653527
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330dfcc430dccc4c310cc4f3100c7cc0c0f30c000000c03303031
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc0fccf3f3cc3fff30bc02330bccdfc34ccd300b033
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 16576653567
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd300b031000303c00c4c31
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3f30b03333cf03f
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 16576653587
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccccd000303c00c4c02
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 16576661207
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc034ccd0000031c0c4c02
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 16579869207
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ff3334c020000031c0c700e
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 16595869207
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ecc383020008c023c0800d3334f000000c0000c4fcd
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ff33cc3f3cfcf33303cf033cf380330ccf0f3
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 16627869207
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdcc34f0dfc3703130c7cc00000cc000c430d
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff00fc3ffcfff03333cf0c2f0080c2c0fbcf3
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 16576677207
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff03f33cfcf30fffc02f334c0230c400000c70313337033
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
