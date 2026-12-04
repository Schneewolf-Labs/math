import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c434M : Machine 4 := unpackMachine4 17573765387
noncomputable def c434tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4bef56b5ad9344bef5001ad9344bef5035ad9344bef5000009340000000000100000000000b8144bef50000091c4bef50000d934
noncomputable def c434tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6b5ade6c0000001dade6c00009035ade6c025f76b5ade64025f70000de64025f7001ade64025f7035ade6400009000ede6c
noncomputable def c434tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1301375123036) c434tlll c434tllr
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4bef96b5ad6ca4bef9001ad6ca4bef9035ad6ca4bef9000006ca025f7035adab6025f76b5adab64bef90000d6ca025f70000dab6000050000058a025f700007ab600000000022810012f001ade7c0012f035ade7c0012f6b5ade7c025f700000382025f7001adab6
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 40455822956) c434tll c434tlr
noncomputable def c434trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1b6b5ad6f20013b035ad6f2025ff035ad6f2025ff001ad6f2025ff0000d6f20001b000ed6f20013b001ad6f20001b035ad6f2
noncomputable def c434trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x12f000edbb7000006b5bcda70012f00000baf000006b5bc483025ff6b5ad6f20000000170483000003b5bc4830000001dbcda7
noncomputable def c434trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1354715813618) c434trll c434trlr
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x96b5ad7f30000901dad7f300009035ad7f30012f035bcfdf025f76b5b2cd70012f001bcfdf0012f6b5bcfdf025f7001b2cd7000090000b7c3025f700012cd700009035bcdbf0012f035adbb70012f6b5adbb700009000fcdbf000096b5bcdbf025f7035b2cd7
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1301376850871) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1352914728690) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x6b5ad035ad01dad001ad000ed0000d0000b0000700000), (unpackWindows 4 4 5 0x25f70012f0000900000), c434t⟩
theorem c434tlll_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tlll.values = true := by
  decide +kernel
theorem c434tllr_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tllr.values = true := by
  decide +kernel
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1301375123036) c434tlll c434tllr (by decide +kernel) c434tlll_closed c434tllr_closed
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 40455822956) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trll_closed : every (GhostNGram.checkLocal c434M c434S 3) c434trll.values = true := by
  decide +kernel
theorem c434trlr_closed : every (GhostNGram.checkLocal c434M c434S 3) c434trlr.values = true := by
  decide +kernel
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 3) c434trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1354715813618) c434trll c434trlr (by decide +kernel) c434trll_closed c434trlr_closed
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 3) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 3) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1301376850871) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 3) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1352914728690) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 17596165387
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fcbc320cc4c3233cbfcc0f30fcc33300000f000ccf330031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcff3f0fcf3f0cccffefffbcfef0f8cfe0ff8cf3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 21378565387
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80310cc4c3233303cc00000c00330fcc
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff33fc833333cfc3f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 22658581387
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccfccdc034ccd00c400003330ccc0c4c32
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 22658621387
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf320ccccf30c34ccd00000cc00c4c32
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 22658693387
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fccfd3ff43cc00000cc00c4c32
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23948165387
noncomputable def c440tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x124920072d0648124801cb419097200001d6486dc800007592000090072d06400001f1cb405124920001d6480000000000800000041f1c20000000000b405204920001d648
noncomputable def c440tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x97202cd2d0646dc80b34b419124922cd2d06481248b34b4191c8122cd2d0646db7001cb4191c6dc0072d0640097001cb419096dc0072d06449b7001cb419206dc0072d064
noncomputable def c440tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 501454619201636) c440tllll c440tlllr
noncomputable def c440tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x204922cd5994972048b35665260492007599497204801d6652524922cd59949000000002140400007c7085014924872cd5a0204921cb356807204872cd5a01249200759949
noncomputable def c440tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7204800001c09c6dc0075998181b7001d6660524920000070225b7001d6660526dc007599816dc80b35665240009007599710097001d66605b6dc00759981
noncomputable def c440tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166164446943561) c440tllrl c440tllrr
noncomputable def c440tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2594160367232) c440tlll c440tllr
noncomputable def c440tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1c8120001d22e7204907c748ba04922d07d21e25c80b41f4879b7202d07d21e812480000487897200000121e00000b41f1c08000500000b0a0001507c72c29b7200000121e
noncomputable def c440tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71b6c01d570f896db00755c3e49b6c01d570f9b6db00755c3e0096c01d570f9249b00755c3e6dc81f1cb48d8000900055c3e0002401d570fa049b00755c3e
noncomputable def c440tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482823051072054) c440tlrll c440tlrlr
noncomputable def c440tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x206db7c755c3e7206df1d570f926db7c755c3e6db6df1d570f9c6db7c755c3e4926df1d570fa049b7c755c3e7206c01d570f800097c755c3e0096df1d570f896db7c755c3e
noncomputable def c440tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x9700007815924a07c72cd4281281f1cb3508025c000020567206cb35570f924a00072cd428126cb35570f8971b2cd55c3e6dc6cb35570fa04a00072cd42
noncomputable def c440tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 321723867421758) c440tlrrl c440tlrrr
noncomputable def c440tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570487628717118) c440tlrl c440tlrr
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166163694749442) c440tll c440tlr
noncomputable def c440trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1c6dc1cb3605681b7072cd8159b6dc41f1e05681b7107c7815926dc1cb360560097107c7815896dc41f1e05649b7000078159b6dc0001e05681b700007815926dc41f1e056
noncomputable def c440trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xb409030000072d0240dc8191cb34b5a4924872d081f9c8121cb4207e6dc6400072d6924991cb34b5a4926400072d6a04990001cb5a25c6400072d6a04991cb34b5a
noncomputable def c440trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2581275462490) c440trlll c440trllr
noncomputable def c440trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1b6cf41f1d52f81b3d07c754bc024f41f1d52f25b3d07c754bd26cf41f1d52f49b3c000754bdb6cf0001d52f0093c000054bc024f0001d52f25b3c000754be06cf0001d52f
noncomputable def c440trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6db6c01cb3d0e049b0072cf4325b6c01cb3d0d26db0072cf430002401cb3d0c025b0072cf4371b3c72cd54be06cf1cb3552f00024000b3d0d249b0072cf43
noncomputable def c440trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324145958311215) c440trlrl c440trlrr
noncomputable def c440trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481566503) c440trll c440trlr
noncomputable def c440trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1c6db7c72cf4381b6df1cb3d0c96db7c72cf4349b6df1cb3d0db6db7c72cf430096df1cb3d0d249b7c72cf4381b6c01cb3d0dc81b0072cf4300025f1cb3d0e049b7c72cf43
noncomputable def c440trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6dc8072d06d2e04921cb41b4b7204872d06d2c97201cb41b4b6dc6cb34b3d0dc81b2cd2cf434926cb34b3d0e049b2cd2cf4325c6cb34b3d0d24921cb41b4b
noncomputable def c440trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 501495354281795) c440trrll c440trrlr
noncomputable def c440trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x126db1cb41b736db6c72d06dcd249b1cb41b738126c72d06dcc96db1cb41b736dc80d2d06d2c00091cb41b7381248d2d06d2dc81234b41b4b25c80d2d06d2c025b1cb41b73
noncomputable def c440trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x81b70d2d06e0d26dc34b41b836db70d2d06e0dc6dc34b41b837206c72d06dcc025c34b41b8381b6c72d06dcc971b1cb41b736dc6c72d06dcc96dc34b41b83
noncomputable def c440trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500119358413683) c440trrrl c440trrrr
noncomputable def c440trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 321685344754507) c440trrl c440trrr
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500118884372291) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165871637094486) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x2d07c72d01cb34b34b7c72c01cb0002d07c70001c0000), (unpackWindows 24 3 6 0x6dc80972081b71c6dc6db7126dc25b70025c7206db71b25c6e06db71b6db6db49b6c96db8126d249b0096dc812812492492000240000), c440t⟩
theorem c440tllll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tllll.values = true := by
  decide +kernel
theorem c440tlllr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlllr.values = true := by
  decide +kernel
theorem c440tlll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 501454619201636) c440tllll c440tlllr (by decide +kernel) c440tllll_closed c440tlllr_closed
theorem c440tllrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tllrl.values = true := by
  decide +kernel
theorem c440tllrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tllrr.values = true := by
  decide +kernel
theorem c440tllr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166164446943561) c440tllrl c440tllrr (by decide +kernel) c440tllrl_closed c440tllrr_closed
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2594160367232) c440tlll c440tllr (by decide +kernel) c440tlll_closed c440tllr_closed
theorem c440tlrll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrll.values = true := by
  decide +kernel
theorem c440tlrlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrlr.values = true := by
  decide +kernel
theorem c440tlrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482823051072054) c440tlrll c440tlrlr (by decide +kernel) c440tlrll_closed c440tlrlr_closed
theorem c440tlrrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrrl.values = true := by
  decide +kernel
theorem c440tlrrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrrr.values = true := by
  decide +kernel
theorem c440tlrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 321723867421758) c440tlrrl c440tlrrr (by decide +kernel) c440tlrrl_closed c440tlrrr_closed
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570487628717118) c440tlrl c440tlrr (by decide +kernel) c440tlrl_closed c440tlrr_closed
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166163694749442) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trlll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trlll.values = true := by
  decide +kernel
theorem c440trllr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trllr.values = true := by
  decide +kernel
theorem c440trll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2581275462490) c440trlll c440trllr (by decide +kernel) c440trlll_closed c440trllr_closed
theorem c440trlrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trlrl.values = true := by
  decide +kernel
theorem c440trlrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trlrr.values = true := by
  decide +kernel
theorem c440trlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324145958311215) c440trlrl c440trlrr (by decide +kernel) c440trlrl_closed c440trlrr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481566503) c440trll c440trlr (by decide +kernel) c440trll_closed c440trlr_closed
theorem c440trrll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrll.values = true := by
  decide +kernel
theorem c440trrlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrlr.values = true := by
  decide +kernel
theorem c440trrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 501495354281795) c440trrll c440trrlr (by decide +kernel) c440trrll_closed c440trrlr_closed
theorem c440trrrl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrrl.values = true := by
  decide +kernel
theorem c440trrrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrrr.values = true := by
  decide +kernel
theorem c440trrr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500119358413683) c440trrrl c440trrrr (by decide +kernel) c440trrrl_closed c440trrrr_closed
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 321685344754507) c440trrl c440trrr (by decide +kernel) c440trrl_closed c440trrr_closed
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500118884372291) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165871637094486) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 23951365387
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33c8ff2333803100000cc0f30c32
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f33ccff3c0ff0ff
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23957765387
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc300cc0f3030c00003000f00f0c
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce3338cf230c8f3203c8ff2
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33ff3803330cc333
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcc3f3fcfff300ffc3f
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 23964165387
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c803230c8f320f3003100000c00330331
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff0ccccf30c38cce3f38ff3
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 23967365387
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c323cc80f20f3003100003c00330331
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff33338fce0ccfc3f
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23973765387
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf230c8f3200c43ccff303310330f0cfc30c0c00003c0f033ccc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f3fcc33333cccfe3fc80fe3ff803f
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23980165387
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00003c00333ccc
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3cbf3230cbc323cc80f2
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33fbcfe3ffbf3e30fbc3e3cf80fe
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f33ccff3f0fcf3f
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 23989765387
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fcc3233f83cc00000cc00c4ffe
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 23996165387
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83cc00003c00330031
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33333f83fe3ff8cf3
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 23999365387
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83cc00003c00330031
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffccf333f8ffe0cccff3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 2373765387
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313f30ccc0f30031cf030c00f03300000300003000cc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cc0e3fcbff23c3bf3233cbc3203c4c323ccbcf2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4933765387
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4f3100c43cc3f30c3103303c0cf033000003000c300ccc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3038ff2ffc8f0ef3c80f233c8f3230cbc32fcc83f2
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 8773765387
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4ccc3f30031c3033c00003000cc000cc
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 10053765387
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4ccc3f30031c3033c00003000cc000cc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 11333765387
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4f3100c43cc3f30c3103330c0cf0330000030000300ccc
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cc0e3fcbff23c3bf3233cbc3200c8c323ccbcf2
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 12613765387
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4ccc3f30031c3033c00003000cc000cc
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cc0e3c38033fccbcf230cbc323ccbff2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 17733765387
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f310f30fcc00c73c003333000003000c300ccc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33fffc8c0e3c38cf2f3c8f3230cbc32fcc8ff2
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 21573765387
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4fcc33303cc00c70c0cf03300000300003000cc
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc0e3fcbff23c3bf3233cbc3203c4c323ccbcf2
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 22853765387
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4ccc3f30031c3033c00003000cc000cc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 24133765387
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4f3100c43cc3f30c3103303c0cf033000003000c300ccc
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc0e3fcbff23c380f233c8f3230cbc32fccbcf2
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1096973387
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3030ccc300cc0f0000c0000300030300c
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dcc34cf1f3c73f1ccc40f100c70310cc70f1
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf23fc8c0ecf34c32c334ccdf334f32
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc333338fce00cfc33
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1096981387
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc43cc00000ccc3333cc
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c343f1c3c4cf1f3c73f1
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c83cdc334ccdf3373cd
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef038f0efc38fce
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1096989387
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1300c400f1c03c7c0cc000c700cc0000000cc303330031
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccdf3337fcf1033370ccd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ef0c3b300e00c3b030e0c0cb3032cf334fccdff334300e
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccfc3330cccf333300ccf0333ccc38f30efcc38c333
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1097013387
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30cccc30f30c0cccfc0000cc03333330000c0033000f00000000c0033000cf0003f00
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d03034cc0d00034c3f133fc4c00d033c4cf31303c4cc31300c40c3130cc4ccf1
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfcb30f2cf3c83f320cccb3332cfcc83c320c0cb303230f34c0cd03334cccd33f373c32
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33ccccc3f3300ccf33cecff383333cc3383f0ecfc38330ecc03b3c0eccc3b3cce
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1097029387
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3100cc4c331300c4cfcc000c4cc3100f300ccc3333000cc000000cc030330c3cc
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f34303233334c0cd03334c3cd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffcb300ecf3cb30f20f3cb33f2cfccb33320fcc803320f0cb3c320ccc830f2
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccc03330cccc0f33ccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 1097037387
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd303c40cf1333c400310000000cc30330c031
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330e0c0cb3032cc03b330e
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1097061387
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f4f33dfccf4333dfc3c40cf1cccf4c0f1300c7c031f0330000000330c0cc000c4f0f1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f333cccccf33300ccff00e0cc383333cc0cbfcfd0c0cb3cfdf33f43cfd3f3f7300e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1097069387
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c43cc00000ccc3333cc
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1c3c4cf1f3c703d
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c467tll c467tlr
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333cccfcefc38cce0ccfc0e3fc8c0e3ccbcfdcff4c3233c8f0e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1097093387
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc303303fc00cf0333c0cff003cc0cf30330c00000030c00330003c0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4033d333c4c3f133fc40f31303c4c03103f30003100cc40cf1
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f20ffc830f20c0cb30320f3c8ccfd30ff4c0fd03cf4cf3d033f4cffd
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccc0f33cff3803330cccf30cecf3383f0e0cc3b330ecfc3b33ce
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1097101387
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7031ccc40f10f333cc00000ccc330031
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f733d03f70fd3fc7ff1f3c43f1cfc703d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0efff4c320ff73fd3ff4f32
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccfcefc38ccef33bfce
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1097109387
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4c0f133f300031300c403cc30f3000cc000000fc0303300fcc
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff43032033f4ccfd30ff4c33d33cf4cff1333c4c3f1300f4c0fd
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3b330e0ffcb3ff2cc03803f20cfc83cf20c3cb30f2cf3cb33f2
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f33ccf3b3fcecfc3b30cecf3380333
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1097117387
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd033f40ff1303f4ccfd033c4c031303c4c0cc0000000cc000c4ccf1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcf333300fcf33f300ccc33ce0ff38330ecc0cb300eccc383333
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1100173387
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c343cc00c43310f00fc000000c033000cc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccff23038f0ec3c8cf230cb3323ccb3f2
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1100189387
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dc0c80310cc40f13f000cc0000cc00f003cc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0ccf3f23fc8c0ec3c8cf2ccc8f3203c83f2
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1100213387
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0f2ccc8f32cfcb03203c430d03300003300fc000c4c32
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1100221387
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0f2ccc8f32cfcb03203c430d03300003300fc000c4c32
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1100229387
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d00c80310cc40f13f000cc00000c033003cc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccff23038f0ec3c8cf230cb3323ccb3f2
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1100237387
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10c340cc0000cc03f00031
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00cf3f2ccc8f32c3c8c0e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1100253387
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0f2ccc8f32cfcb03203c433d03300003300fc000c4c32
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1100269387
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f10cf40cc0000cc03f003cc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc8c0e3c38cf2ccc8f32c3cb3f2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1100293387
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc40f13f000cc00000c033003cc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccff23038f0ec3c8cf230cb3323ccb3f2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1100301387
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0f2ccc8f32cfcb03203c433d03300003300fc000c4c32
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1100309387
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dc0c80310cc40f13f000cc0000cc00f003cc
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccff23038f0ec3c8cf2ccc8f3203cb3f2
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 3663365387
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc7fcf1f33c4fcf10cfc70031033c700cc0000000cc000c70cf1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cfc00fc0ccfc333303ccf0cefc33b330e0c0c8330efcc380333
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 11343365387
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c40310cc40f13333ccc00000c003303cc
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23ccbf3233c8c323fc7ff100cbc32
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ff38033c0cff0e303bc0e3c3bcce
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30fc3cf3f3c03f30f
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 16463365387
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c433f1cc3c4f0f1fc3c40031cc0c430cc0000000cccc33030f1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc33f00cccc0f3f00fc330e3c338f00e0c0c8f032fc03bc033
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 24143365387
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c40310cc40f10f30fcc00003c00333fcc
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f323fc7ff130c80f2
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffcec0cc3330338ccef038f0efc3bcce
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fcfcc03fc0ff33f
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 16479365387
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7fcc00c7ccc00000cc3330fcc
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ff1ffc4cf13cc7f3103c7cf1
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bff23ccbf32f3c8c0e
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fff3833300ffc3f
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1125781387
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4c0f1300c40031c00c400f13033000ccc0330f0c000000f000fc303c0cc
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030d30c37300dff3c4300d00c343cf1cf3c4ccf1033c70cf1f33c4fcf1
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb30323f3343ccdcf337fccd333340ccdc3334f30d0cc37330dfcc37cccd
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc333330ccfc333ccccff33e00ccf333ecc0f8333e3ccfb0333
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
