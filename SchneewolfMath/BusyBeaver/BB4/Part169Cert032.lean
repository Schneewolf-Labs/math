import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1306M : Machine 4 := unpackMachine4 25355845357
noncomputable def c1306tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35754df9ae8f5d537e6ba0b754df9ae855d537e6ba2f754df9ae8d7bc0026073def000981c000000006000003de9180015400260700554df9ae8
noncomputable def c1306tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaabbf35ba9baaefcd6ea40028130ba9000afcd6ea405bbf35ba9f7bd37e6be00000003281bab537e6be15af4df9af8d7bd37e6be00003d23281
noncomputable def c1306tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733715864312) c1306tlll c1306tllr
noncomputable def c1306tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753f35be9bdd4fcd6fa7debbf35ba90154fcd6fa4b753f35be9f5eefcd6ea55abbf35ba955eefcd6ea6f7bbf35ba9d5eefcd6ea75ebbf35ba9
noncomputable def c1306tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550000382f7bc0000e095af3f35bf9d7bcfcd6fe7def3f35bf9f7bc04c2fe4aad3f35bf9f5d4fcd6fa55af0130bf9d7bc04c2fe6ead3f35bf9
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3673605495785) c1306tlrl c1306tlrr
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789132303273) c1306tll c1306tlr
noncomputable def c1306trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35ef001df4e016f37e555b5eb80096c2f7ae0025b095af001df4ebab40ecfcf95af03b3f3e000af7a54380554defd262ab5d9bfcf805b80096c2
noncomputable def c1306trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb75766fd6655d5d9bf5995abcdf9556d7af37e555bdebcdf9556bdef37e555b57bcdf9556baaf37e5558b7bcdf955655ef37e555bd7bcdf9556
noncomputable def c1306trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733313209686) c1306trll c1306trlr
noncomputable def c1306trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d768000ea7016e00766dc0004def4830001d9bde5cb768000ea7f7bc0003dd8aa38000483d5d5d9bf59bd75766fd66d7bc0003ddbde38000483
noncomputable def c1306trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf7bdd9bf3eeead766fcfb56bdd9bf3ef5ef766fcfbd7bc0ecdf7fdef03b37dff7ae00766dc00283b37df56bc0ecdf7caad766fcfb
noncomputable def c1306trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3705348938167) c1306trrl c1306trrr
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261346544998) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b37e41d9f66f9bdef7a40048000), (unpackWindows 24 3 5 0xf7bdaf795af5d5a2ab5ef5f5ebab57f5efabdef7baaf72def755caab80b7f5d5abaaf752aea2dd402a80028000), c1306t⟩
theorem c1306tlll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlll.values = true := by
  decide +kernel
theorem c1306tllr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tllr.values = true := by
  decide +kernel
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733715864312) c1306tlll c1306tllr (by decide +kernel) c1306tlll_closed c1306tllr_closed
theorem c1306tlrl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlrl.values = true := by
  decide +kernel
theorem c1306tlrr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlrr.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3673605495785) c1306tlrl c1306tlrr (by decide +kernel) c1306tlrl_closed c1306tlrr_closed
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789132303273) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trll.values = true := by
  decide +kernel
theorem c1306trlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trlr.values = true := by
  decide +kernel
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733313209686) c1306trll c1306trlr (by decide +kernel) c1306trll_closed c1306trlr_closed
theorem c1306trrl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trrl.values = true := by
  decide +kernel
theorem c1306trrr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trrr.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3705348938167) c1306trrl c1306trrr (by decide +kernel) c1306trrl_closed c1306trrr_closed
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261346544998) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 6155845377
noncomputable def c1307tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ccf0f3003cc30333c0ccc0f33c0f00033300f0000c000f0303c300cc
noncomputable def c1307tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4ffcc0ff333fccfff330fcc33f33f3ccccf30f3cc03f33cfcc
noncomputable def c1307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1307tlll c1307tllr
noncomputable def c1307tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc332f0cc80332c00c8c032c0ccb33f13cfc7c3f1c0fc4c3f10cfc7f3f1
noncomputable def c1307tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fc8ff320fccb3f32ffccb0f3233ccbf332cccc8f33203ccbcf32
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1307tlrl c1307tlrr
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1307tll c1307tlr
noncomputable def c1307trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0e0fc3b0f0e0c0380f0e33c3bcff23003b0ff2f0fc80ff233fcbc00e
noncomputable def c1307trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f33c3cf3033c00cc30330c3ccf0cefc33830ce3fc3bff0ecc3380033
noncomputable def c1307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1307trll c1307trlr
noncomputable def c1307trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033f000ffffcc000f3003c3ff3cffccf3f30cfcf33f3fcfccfff3
noncomputable def c1307trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcf03f3f0fcf33f3cc3cf0cf3c03cf0c33f30cfc0f3f33cf
noncomputable def c1307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1307trrl c1307trrr
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1307t⟩
theorem c1307tlll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlll.values = true := by
  decide +kernel
theorem c1307tllr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllr.values = true := by
  decide +kernel
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1307tlll c1307tllr (by decide +kernel) c1307tlll_closed c1307tllr_closed
theorem c1307tlrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrl.values = true := by
  decide +kernel
theorem c1307tlrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrr.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1307tlrl c1307tlrr (by decide +kernel) c1307tlrl_closed c1307tlrr_closed
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trll.values = true := by
  decide +kernel
theorem c1307trlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlr.values = true := by
  decide +kernel
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1307trll c1307trlr (by decide +kernel) c1307trll_closed c1307trlr_closed
theorem c1307trrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrl.values = true := by
  decide +kernel
theorem c1307trrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrr.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1307trrl c1307trrr (by decide +kernel) c1307trrl_closed c1307trrr_closed
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 12555845377
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31404014a3e13d25c14a68026149f0529a84f8527c00014024f4970000584f3d25c0000000000c000000714643000052800094870014a2613d25c
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14a68025c7d48000584f4972a00040024f3528001084f3cd4a0000093d2405800003cf490160052800001c08000500000a0e00015c519283800050094972a
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1368442113) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1034f84f70fc001084f7143701034000970fc040d2613dc3f00528f8525da85287000009030052897146998014a3dc51a660052898525da8001000971437
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa69f3e13e17314a5e13e13d2ca69f0002617329a7c984f85cc01573e13cf4b00000f714650c015700024f4b0055c984f3d2c529700984f4b
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 633674051) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90823609229138) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x213e10098613dc00971c5193dc5097143e13c984f84f3c024f000240000), (unpackWindows 5 3 6 0x529a00040014a000140000), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1368442113) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 633674051) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90823609229138) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 15115845377
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f30c3fc0f0e00fc8300ecc0cc00f1300c8c0cc000c0f00c0cf303332
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 25355845377
noncomputable def c1310tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf6b497be573ded25ef95cd7bc04be573dad012f95cf7b404be5735ad25ef95c000a04be573dad000991cf7b40026470055000991c0000000060000076b9180d6b400264735ad012f95c
noncomputable def c1310tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd6b40000e0bdad000038200015c8ca075ef3def95c0000000ca040550000382f7b4f7be5735ad3def95cf6b4f7be5700553def95cd7bc97be570002bdef95c2ab4f7be5715af3def95c
noncomputable def c1310tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1490124994908) c1310tlll c1310tllr
noncomputable def c1310tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf7b400274fb5ef0009d3ed6b400274f80028132baa000af7caeabdad0009d3ef7b4000349b5ad0000d26f6b4000349800025f2816000a0001438002f6b950e0000f7ca05b5ef0000d26
noncomputable def c1310tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2097bdb280083def6cad7bcf7bf4fbdad3defd3ef7b4f7bf4f8008012f6cad7bc97bf4fbdad25efd3ef7b497bf4fb5ef012fd3ef6b404bf4fbded012fd3ed6b497bf4fb5ad3defd3e
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572845374) c1310tlrl c1310tlrr
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4255507284866) c1310tll c1310tlr
noncomputable def c1310trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154f7cafab5ad3df2beaf7b497cafab5ad25f2beaf6b497cafab5ef25f2beaf7b404cafab5ad0132beaf6b404cafa805527b5d662ab497f7d58aad3dfdf560154fed759b5ef0132bea
noncomputable def c1310trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2004f6adc00825fdab7d68e000120d5af3df2bfa2a8e000120fda3800048356bc97cafe95af25eff7656bcf7bfdd95af0009f76f7b4f7cafab5ef3df2bea56bc04bfdd8aad3df2bfa
noncomputable def c1310trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4238392372202) c1310trll c1310trlr
noncomputable def c1310trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7ae04bdf2fdeb812f7cbd6ae04bdf2fdab80097cbf7ae0025f2fdab812f7cb016e0025f2c00027b5cc30000fed730c106a5efebf041a0027afc106812febf041af7bfaff5ab80097cb
noncomputable def c1310trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35ebbdef7cbf7aef7bdf2f5abbdef7cb2aaef7bdf2d5abbdef7cbf6aef7bdf2f5eba5ef7cbf7ae97bdf2f5aba5ef7cb2aae97bdf2d5aba5ef7cbf6ae97bdf2c05bbdef7cb
noncomputable def c1310trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24601622475) c1310trrl c1310trrr
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2212485815) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733635403606) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7f52fe813ded72fed53dabdef4bde04bc0048000), (unpackWindows 10 3 5 0x35ef2b5ef7b5ed6b5ad155a002002a80028000), c1310t⟩
theorem c1310tlll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlll.values = true := by
  decide +kernel
theorem c1310tllr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tllr.values = true := by
  decide +kernel
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1490124994908) c1310tlll c1310tllr (by decide +kernel) c1310tlll_closed c1310tllr_closed
theorem c1310tlrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrl.values = true := by
  decide +kernel
theorem c1310tlrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrr.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572845374) c1310tlrl c1310tlrr (by decide +kernel) c1310tlrl_closed c1310tlrr_closed
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4255507284866) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trll.values = true := by
  decide +kernel
theorem c1310trlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trlr.values = true := by
  decide +kernel
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4238392372202) c1310trll c1310trlr (by decide +kernel) c1310trll_closed c1310trlr_closed
theorem c1310trrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrl.values = true := by
  decide +kernel
theorem c1310trrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrr.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24601622475) c1310trrl c1310trrr (by decide +kernel) c1310trrl_closed c1310trrr_closed
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2212485815) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733635403606) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 11275845397
noncomputable def c1311tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a2526d77015928949b5dc0a7142526d75014a70949b5d41929c2526d750005280009487145142526d7500000000000c0000006d02430000000949b4051c5142526d750
noncomputable def c1311tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5145000094a11464a3d26d77065928f49b5dc1c64a3d26d77000528f49b5dc0564a3d26d77051928949b5dc1964a2526d77071928949b5dc0a64a3d26d770
noncomputable def c1311tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182837381093232) c1311tllll c1311tlllr
noncomputable def c1311tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a6526d764a4000549b5d9290056526d764a4529949b5d92929c50f3cf4a1000000000c50129c5000094a10a7140093d28429c5093cf4a1000004090c501
noncomputable def c1311tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29c5126d76544a71949b5d9295145126d76545c51449b5d9515196526d764a5965949b5d9297146526d764a4565949b5d9292996526d764a5c65949b5d929
noncomputable def c1311tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449889863977) c1311tllrl c1311tllrr
noncomputable def c1311tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164666880644) c1311tlll c1311tllr
noncomputable def c1311tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15b4092839c64a49b5d9710052800001c08000500000a0e2992926d765c5464a49b5d97164a7126d76544014a49b5d9711592926d765c5964a49b5d971
noncomputable def c1311tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a70949e50d8529c3cf7943664a70f3de50d8529c2527943664a70025e50d8529c24f7943614a70001e50d9929c0007943614a70025e50d9929c24f79436
noncomputable def c1311tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1418575748134) c1311tlrll c1311tlrlr
noncomputable def c1311tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a64949b2979929c3cf3cd4a00564949b297852992526ca5e64a7000093529929c0093cd4a64a70f49e50d8529c2526cd4214a70f49b3509929c24f3cd4a
noncomputable def c1311tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a64f49b2978a7192526ca5e00564f49b297852993d26ca5e51964949b297996592526ca5e71464949b297856592526ca5e29964949b2979c6592526ca5e
noncomputable def c1311tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449276508766) c1311tlrrl c1311tlrrr
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90830994379830) c1311tlrl c1311tlrr
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90831205030225) c1311tll c1311tlr
noncomputable def c1311trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1464a00949c6e65928025271b8a7193d26ca5e15928025271b8a64a00949c6e51964f49b297996593d26ca5e71464f49b297856593d26ca5e29964f49b2979c6593d26ca5e
noncomputable def c1311trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71928f3d271b8a64a3cf49c6e51928f3d271b9964a3cf49c6e6592893d271b9c64a24f49c6e1592893d271b8a64a24f49c6e5192893d271b8564a3cf49c6e
noncomputable def c1311trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499496116329582) c1311trlll c1311trllr
noncomputable def c1311trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7145093cf85e9c5140093e17a29c50024f85e9451424f3e17a71450000985e8a7140002617a71450000085e8a7140000217a51450000985e945140093e17a
noncomputable def c1311trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51450025e521945140007948671450001e5218a7140007948629c50025285e8a71424f4a17a51450f3cf85e9c5143cf3e17a29c50f3cf85e8a7143cf4a17a
noncomputable def c1311trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183704961147258) c1311trlrl c1311trlrr
noncomputable def c1311trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357427178381690) c1311trll c1311trlr
noncomputable def c1311trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x714840000240ca7143cf7948614a1c0000240d45210000090329c5093de521945143cf7948629c50025e5219451424f794867145093de5219c5143cf79486
noncomputable def c1311trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71484024f78fdc52100025e3f29c34024f78fd45210093de3f0001402526caca70d00025e3f29c340000789d452100001e27714840000789d452100025e3f
noncomputable def c1311trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1236535555) c1311trrll c1311trrlr
noncomputable def c1311trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5145002526d4dc5210093cf4b7148493cf3d2dc5213cf3cf4b51484f3cf78fdc5213cf3de3f5148493cf78fdc52124f3de3f29c34f3cf78fdc52100024f4b
noncomputable def c1311trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29c34f3d279bd929c3cf49b5329c34025279bca70d24f49e6f14a7093d26d4d929c24f49b5329c5002526d4c529c00949b5364a7002526d4c529c3cf49b53
noncomputable def c1311trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164676467539) c1311trrrl c1311trrrr
noncomputable def c1311trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183674896375359) c1311trrl c1311trrr
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164676662406) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449679161950) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x3d26c949b3cf4893d20094926d03cf3c93cf0093db409000240000), (unpackWindows 24 3 6 0x64a70529c29c65c65965965465929964565971465451964a64529900564a71471451451471929964a51928a64a15928014a000140000), c1311t⟩
theorem c1311tllll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllll.values = true := by
  decide +kernel
theorem c1311tlllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlllr.values = true := by
  decide +kernel
theorem c1311tlll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182837381093232) c1311tllll c1311tlllr (by decide +kernel) c1311tllll_closed c1311tlllr_closed
theorem c1311tllrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllrl.values = true := by
  decide +kernel
theorem c1311tllrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllrr.values = true := by
  decide +kernel
theorem c1311tllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449889863977) c1311tllrl c1311tllrr (by decide +kernel) c1311tllrl_closed c1311tllrr_closed
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164666880644) c1311tlll c1311tllr (by decide +kernel) c1311tlll_closed c1311tllr_closed
theorem c1311tlrll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrll.values = true := by
  decide +kernel
theorem c1311tlrlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrlr.values = true := by
  decide +kernel
theorem c1311tlrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1418575748134) c1311tlrll c1311tlrlr (by decide +kernel) c1311tlrll_closed c1311tlrlr_closed
theorem c1311tlrrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrrl.values = true := by
  decide +kernel
theorem c1311tlrrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrrr.values = true := by
  decide +kernel
theorem c1311tlrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449276508766) c1311tlrrl c1311tlrrr (by decide +kernel) c1311tlrrl_closed c1311tlrrr_closed
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90830994379830) c1311tlrl c1311tlrr (by decide +kernel) c1311tlrl_closed c1311tlrr_closed
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90831205030225) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trlll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlll.values = true := by
  decide +kernel
theorem c1311trllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trllr.values = true := by
  decide +kernel
theorem c1311trll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499496116329582) c1311trlll c1311trllr (by decide +kernel) c1311trlll_closed c1311trllr_closed
theorem c1311trlrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlrl.values = true := by
  decide +kernel
theorem c1311trlrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlrr.values = true := by
  decide +kernel
theorem c1311trlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183704961147258) c1311trlrl c1311trlrr (by decide +kernel) c1311trlrl_closed c1311trlrr_closed
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357427178381690) c1311trll c1311trlr (by decide +kernel) c1311trll_closed c1311trlr_closed
theorem c1311trrll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrll.values = true := by
  decide +kernel
theorem c1311trrlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrlr.values = true := by
  decide +kernel
theorem c1311trrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1236535555) c1311trrll c1311trrlr (by decide +kernel) c1311trrll_closed c1311trrlr_closed
theorem c1311trrrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrrl.values = true := by
  decide +kernel
theorem c1311trrrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrrr.values = true := by
  decide +kernel
theorem c1311trrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164676467539) c1311trrrl c1311trrrr (by decide +kernel) c1311trrrl_closed c1311trrrr_closed
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183674896375359) c1311trrl c1311trrr (by decide +kernel) c1311trrl_closed c1311trrr_closed
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164676662406) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449679161950) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 16395845397
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3fa9a5e0d1fbea697834eb700026871fb9a697834c3f69a5e0d00550009a1c9b7000268700002697814000000006000005e091807eca00268736dc0009a1c
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001438002de0950e01540000e0a6dc0000382db700000e09fb980096d1c3f60025b470fea6976c10000000ca0400041232817efa9a5db05fb28000382
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3366583272065) c1312tll c1312tlr
noncomputable def c1312trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3f604d265db878000da72a8e000120db83800048300014bc120dfd68134c5edf5a04d3178aac26977c27eda000309805552f0c26eb700025f4b6538000483
noncomputable def c1312trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b87d2f0ef7c3f74bc3bdd587d2f0eef6e1f4bc3bbd587d2f0ef77eda04d2f8dfd68134be3c3f74bc3b3d5878134ddfdcda04d2f8f7d68134be3
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672353195) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3794200955942) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x134b8134a5e178240048000), (unpackWindows 18 3 5 0x1fbee1fdc3f7d6e36dc4db82ab0fdcdb87ab0fdf5afeb5fb6ee6d0154fd940028000), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3366583272065) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trl.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trr.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672353195) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3794200955942) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 17675845397
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55426ea26000a0001438002cdc950ebb6e0000e08000392328101540000e0b2db8000382cb6e00260728db800981cbb6e00260700002613714000000006000004dc9180015400260700000003281
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6dda04c337db968130cdf551a04c2f3db968000ba7000a04c26ad5468130cdf000109b920caa380004836dce000120eedc80096c2a36e0025b0a8dc80096c2cb720025b09b768000ba7
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732868720314) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1309813084dd37240048000), (unpackWindows 13 3 5 0x65b9bb7346e72dbddb7a36e5551b96b6ed551a02a80028000), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732868720314) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 24075845397
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003923281bab49866b2352f2619ac8f4bc9866b2352f000981cf4bc002607000026197140000000060000065c918001540026070aad2619ac8
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab400764daead001d936000a0001438002e5c950e01550cbb4980550000382d4bc0000e095a94335bf955d50cd6fa65754335be997a50cd6fe7d2f0000382
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22887488489) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d404c359a5750130d66baae986555b52ba619556f4ae986555aead00096c2d4bc0025b0aead261d936f4bc00764d8aad261d9362ab49865ae8aaba619556
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a90130cfb97a404c33ee5e68000ea7000a04c32ad5a68130ee7978e000120c000432e48397a40003dd95a90130f762a8e000120d5a68000ea7
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488474607478) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654748854582) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x130c8130865d97240048000), (unpackWindows 15 3 5 0x1e97b52f5d5a2ab5e95f52bdd572aaf2f495a94aea55d402a80028000), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22887488489) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488474607478) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654748854582) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
