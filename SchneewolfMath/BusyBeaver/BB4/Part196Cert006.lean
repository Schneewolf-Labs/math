import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c448M : Machine 4 := unpackMachine4 1333471457
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x53cb556074892d54556800748574b255001d214f2c95400749544b255001d255d2c95400749574b54c001d25512d53000748574b54c001d20000090c0000000000c00000056164300007495859243000070053df48
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x748900575a2d1d224b55d68b474890053da2d007485755309401d255d54c251d224b55168b400003cb545010000053df587400000000c5011d224b55d55a0748900000501000021643140401d255154c25
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128131765065064) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x748c2d544b561d230015d2d59225a44b55d4648968000574f9225a3cb55d4648969d2d5751800002d51470200000b56164780000003147020001dd2d5852474892d585a650000190c51c0801d200014f26
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x744b552170001dd2d5485c00078590d21748969d2d5461800070000d2170001cf2d5485c00160053cb7e48968f2d54619225a44b55d7648968000575d9225a3cb55d7648969d2d575d9225a44b55186
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128145404939094) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31217508681) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xb5612d574015d56165d2d544b54f2d52d544014f55d2c574b5512c53cb0001616430000c0000), (unpackWindows 4 3 6 0x74874890001c0000), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128131765065064) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128145404939094) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31217508681) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1336671457
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf78af2e4eea80ab6653baa02de2c4eeade378b1000e02af2e4ee480002810000000ca040771579acc00000000600077000048c01dd15e6b300002f33281
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000dc5c003af3371775591bc6eb807716f15d601dd1bc575807700055a675580016eb8000157999e00000194e080006665382000115e6679d5616f1bae
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025119532645) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8af255e6f1b80b75e671bc4b78de2b015600140018000), (unpackWindows 4 3 5 0x3baa03b80038000), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025119532645) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1336711457
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33031cf0c4ccfc30ff0cffc30cf0cf3c000c0c03c330f0c0fc
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc433f1ccfc40ff1cc3c43cf1cfcc400f10c3c73cf1
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03e330fb3fcd00fc80ff2cc3373ccdcf037330dcfc3733cd
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffe0c33c3ccf00ff8c3fe33cf8c0fe333f80ffe
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1336719457
noncomputable def c451tllll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x363c0005251a01c31e4ac643c5b4e00001d131f99000004c2800000000030001c300000240c7e380000130a01c304454643c
noncomputable def c451tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x7e88474b554805cd9ade58cfc4d740527514503089ade4fcd0417e00052f2505cd81444cca4748000053b301f5f8001564ec
noncomputable def c451tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 53361013728376) c451tllll c451tlllr
noncomputable def c451tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x6e600527456616db89dee15546e606b4787561d231edae0d48368c4b6b83521d2312dae0d48368c7b6b835216db91d2e1554
noncomputable def c451tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x4d746b476387105f9edad7e0c7d7e7b6b5f83105f92dad7e0c5b6c7b6b476801c812dade5c807207b6b79721f5f92dad7e0c
noncomputable def c451tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 402082719669664) c451tllrl c451tllrr
noncomputable def c451tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 556492972184864) c451tlll c451tllr
noncomputable def c451tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x363300051a115f9640000281500070511150c40000ac3c14014e1d0000050040000000c14010000150f05005f8bc00002815
noncomputable def c451tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x173605255d3c505f8004d0ce17d7e001343385d1440014c09d00076b792b2041c3044a4b489070c793f2d2243065ade4d0ad
noncomputable def c451tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 53206394894421) c451tlrll c451tlrlr
noncomputable def c451tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 8 5 16 0x36637b6b52795f56dad1d2db136634b6b52795f97c9ded21ad7d7e001343645f97d1d2d21ad415b6b474b6c56db91e1e2d817d5b05277b4e56db89d162d816e856b47564b41c5dedadc90574634b6b52475d18dedad491d415b05277b4e505f8004d0d91
noncomputable def c451tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 31186523900165) c451tlrl c451tlrr
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 52931176961025) c451tll c451tlr
noncomputable def c451trlll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x17366b83778c505f9ed55c6217d7e7b557188505f92d55c6215b4d4b6b687d56d35edada1f54d74053b5d805f5f92d55c621
noncomputable def c451trllr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x5b4e0005271d8001ca4b45c3200073f2d170c80001e4ac3c1e000003050700800003c141c02000011150f0781c3000144426
noncomputable def c451trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 340649661292081) c451trlll c451trllr
noncomputable def c451trlr : GhostNGram.LocalTree 4 := unpackTree4 2 8 5 16 0x700030c05c5d0555c56dfa4d7d55715b7e85d044d0d6dfa5b4d3b5d7d7496d360dddf5d24d7d13435b7e9056e1e2d35ba415b458b4d6e9f56d162d35ba1741277b6b5b81c5e0ddd04da1741474b6b5b935f51d2dad6e4d7d277b6b5b9f56e1e2d35ba
noncomputable def c451trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 31183970043098) c451trll c451trlr
noncomputable def c451trrll : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x7d7e000a382fc1c5de4fcd8b7417e000a382fc1c31e4d0886700072b0f0c05c001dadc8805f070c111e2219c1c5c44a4d8b7
noncomputable def c451trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 8 4 8 0x174105257e5dd05f8002991677d7e000a6459df56dada1b137415b00134e43df56c004d390f415b6b686c4dd35d014c20147
noncomputable def c451trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 102083125113039) c451trrll c451trrlr
noncomputable def c451trrr : GhostNGram.LocalTree 4 := unpackTree4 2 8 5 16 0x5b4d4787748bd6db89d9982175b4d2745748bd35f5ae0df9df7d5b7b556e71c5d05ae0df9df5b6e47566085df56d2d55b9c74d746b528c63d056d2d55b9c77d7e7b48885fd05f92d22217f7d7e4b48885fd05f9ed22217f17366b528c63d056ded55b9c7
noncomputable def c451trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 340797416143223) c451trrl c451trrr
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 121672314903) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 8 486070384695789) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 2 8 0x47876b83277b6b797b6b4b6b7b554b55474b6b472745793f053b792b1129052705251115001305112b0f150f000500030000), (unpackWindows 15 2 8 0x7d7e417e4d7d4d745b6e7d5b415b5b4e5b4d174117360717070c00070000), c451t⟩
theorem c451tllll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tllll.values = true := by
  decide +kernel
theorem c451tlllr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlllr.values = true := by
  decide +kernel
theorem c451tlll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 53361013728376) c451tllll c451tlllr (by decide +kernel) c451tllll_closed c451tlllr_closed
theorem c451tllrl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tllrl.values = true := by
  decide +kernel
theorem c451tllrr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tllrr.values = true := by
  decide +kernel
theorem c451tllr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 402082719669664) c451tllrl c451tllrr (by decide +kernel) c451tllrl_closed c451tllrr_closed
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 556492972184864) c451tlll c451tllr (by decide +kernel) c451tlll_closed c451tllr_closed
theorem c451tlrll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlrll.values = true := by
  decide +kernel
theorem c451tlrlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlrlr.values = true := by
  decide +kernel
theorem c451tlrl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 53206394894421) c451tlrll c451tlrlr (by decide +kernel) c451tlrll_closed c451tlrlr_closed
theorem c451tlrr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlrr.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 31186523900165) c451tlrl c451tlrr (by decide +kernel) c451tlrl_closed c451tlrr_closed
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 52931176961025) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trlll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trlll.values = true := by
  decide +kernel
theorem c451trllr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trllr.values = true := by
  decide +kernel
theorem c451trll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 340649661292081) c451trlll c451trllr (by decide +kernel) c451trlll_closed c451trllr_closed
theorem c451trlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trlr.values = true := by
  decide +kernel
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 31183970043098) c451trll c451trlr (by decide +kernel) c451trll_closed c451trlr_closed
theorem c451trrll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trrll.values = true := by
  decide +kernel
theorem c451trrlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trrlr.values = true := by
  decide +kernel
theorem c451trrl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 102083125113039) c451trrll c451trrlr (by decide +kernel) c451trrll_closed c451trrlr_closed
theorem c451trrr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trrr.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 340797416143223) c451trrl c451trrr (by decide +kernel) c451trrl_closed c451trrr_closed
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 121672314903) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 8 486070384695789) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1336751457
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeea80b78c50000bccca04eea80b78b5000e02af2e4ee4800028100000000600077000048c01dc55e6b300000003281
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xebccdc5dd588005bde000e000dc5c07700055a600000194e080006665382000055e6679d568005bae
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025021490917) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xabcaf33015600140018000), (unpackWindows 4 3 5 0x3baa03b80038000), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025021490917) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1336799457
noncomputable def c453tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf0600ab9bcef600016eb18c600009bcec1800026f19d80005bac00000000600078000048c3f600016eb21d80005bac
noncomputable def c453tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c98005cad0000bdd4a058c98000795ec2e0001e560c9800028183180016790f04800028163260000a040000003281
noncomputable def c453tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32234781652) c453tlll c453tllr
noncomputable def c453tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380abdc1676002af6c61d800abdb1ef6002af6c407800abdb1831802af6c4f0600abdb1ec1802af6c4fd800abdb1
noncomputable def c453tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec1855efaca0c6157beb23c1855efac807800055a600000194e080006ea5382000055eea798c6157beb2
noncomputable def c453tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033879861229) c453tlrl c453tlrr
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418365873) c453tll c453tlr
noncomputable def c453trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf0e957bec201fa55efb098ce957bec2833a55efb0bbd8157beb23f6055efac99d8157beb2876055efac8003957bec2
noncomputable def c453trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800381783180015738f0600055ceec18001573bbde957bec23f7a55efb099de957bec2877a55efb098c600055ce
noncomputable def c453trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4058363969218) c453trll c453trlr
noncomputable def c453trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78156f65f6760003d97e1d8000f65fef60003d97fb0600b964f6318003d93e0c6000f64f3c1802e593cfd8000f65f
noncomputable def c453trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7a02ae1bd9de80ab86f877a02ae1bfb0e80ab86f633a02ae1be0ce80ab86f3c3a02ae1bcfde80ab86f
noncomputable def c453trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957787759) c453trrl c453trrr
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 989288471) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32234782386) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xabdaf75015600140018000), (unpackWindows 20 3 5 0xef7b0ef59de9fbdec3a78760ceb19d01fbdec21d833b03f6003c3b061e0c8318c6300038000), c453t⟩
theorem c453tlll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlll.values = true := by
  decide +kernel
theorem c453tllr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tllr.values = true := by
  decide +kernel
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32234781652) c453tlll c453tllr (by decide +kernel) c453tlll_closed c453tllr_closed
theorem c453tlrl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlrl.values = true := by
  decide +kernel
theorem c453tlrr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlrr.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033879861229) c453tlrl c453tlrr (by decide +kernel) c453tlrl_closed c453tlrr_closed
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418365873) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trll.values = true := by
  decide +kernel
theorem c453trlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trlr.values = true := by
  decide +kernel
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4058363969218) c453trll c453trlr (by decide +kernel) c453trll_closed c453trlr_closed
theorem c453trrl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trrl.values = true := by
  decide +kernel
theorem c453trrr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trrr.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957787759) c453trrl c453trrr (by decide +kernel) c453trrl_closed c453trrr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 989288471) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32234782386) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1339847457
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0fe3fcbff2c3fb0f10fc8c3100c303c03c73f2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1535047457
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f100c303c30c70f1
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ffc3333f3c303fb0fe0f0cfc3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1599047457
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff230c40f100c003cc0f30f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cfc3c3f83c3cf0ffc3
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1727047457
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc400f1033c433f103cf0cf3c000c00f30300f33031
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0fc30ff0c30cf03ff8cffecffc403f2303f833c3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1855047457
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc803f2cf3c733f1cffc73031003c4c33c000c0c03c33cf330f1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33c3cc30cf0c3fc333ff830c303cf8c0fe30ff80cc3
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 2239047457
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f100c303c30c70f1
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f303fb0fe0fccff3
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1365447477
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f133cf3cf3c003c7c03c000c3c030300f00f3c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33cf0030c33c33ce00fc833f2ccfcb33ce
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1397447477
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0030c33c33fecc0c803f2ccff8cffc003c4c03c000c3c03003ff0f0f1
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1413447477
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbcf1c3c4cf130cb0fcc0c703c00c303003f00f1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff3bc03f03c3cecf3bff2cfc8ff23038fce
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1419847477
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c803230cbcf233c40f1c3c703c00c3030c0c7cf1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03ff38c03f03c3cecf380ceffc800ec338fce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1423047477
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc8c3233c7cf133cb03103c403c00c3030c0f30f1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33cfceff383ce3fcbff2cf3bc03
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 1429447477
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c8f0f1fc3c7c0313fcf3ff3c003c43f3c33cf3cf3cf00f00030f00c0c03c03cf33f3c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3c00cf3cefcf3bf00f0cf38f3f2fcfc833f2fc3c803f2ccfcb33ce
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1435847477
noncomputable def c466tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x217525df517501dd4800df5d4217520df5175085d49f5145d4077520df517501dd4977d45d4077525145175085d4945145d421752000003000000000000c007752000003000074800002c3077527d451750
noncomputable def c466tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1dd4837d745f217520df5d17c85d49451745f077527d45d17c85d49f51745f077520000d17c85d48000345f077527d77d7501dd4945df5d4217525177d75085d49f5df5d4077525145d17c
noncomputable def c466tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 588590911838032) c466tllll c466tlllr
noncomputable def c466tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x76169f5df64c401dd0000df497616977d464c5d85a0037d9317616945df64c5d85a5145193176169f51464c400000000c50185d4977d745f0b1c80000050176168000064c5d85a0df51931
noncomputable def c466tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x77437d77d24b1dd0df5df492c775f5177d24785d7d45df4976175f5177d24785d5145df497617545177d2401dd5145df491e17400037d25d85d0000df492c77545177d2401dd7d45df49
noncomputable def c466tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 195562745945929) c466tllrl c466tllrr
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 131195647414652) c466tlll c466tllr
noncomputable def c466tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1e16837d4654401da5df5195100769f5146544785a7d4519510076837d46545d85d5df5df490076945146544b1dd5df5df497617437d77d2401dd5df5df491e17577d77d24785a51451951
noncomputable def c466tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1f514507800000df5141e752440000303800005145141e1d22d451450780000003147020000145141c0801da7d77d9510076800df654401da5177d9511d22c00001c0800007d450702
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132329518733649) c466tlrll c466tlrlr
noncomputable def c466tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85d49f50c391877520df30e461dd49450c391a175251430e461dd49f50c391801d27d450e2e1dd48000c391922c700015d220000177d45078748b5df5141e00749451438ba175200030e46
noncomputable def c466tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x775f30e8528b1dd7cc3a14a2c775430e8528785d50c3a14a76175430e8528785d00c3a14a76174030e852801dd00c3a14a1dd4977cc391a17525df30e462c774030e852801dd50c3a14a
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 588591142211142) c466tlrrl c466tlrrr
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128140583441438) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132341061508937) c466tll c466tlr
noncomputable def c466trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85d84001975a8000751465d6a7524545df3179d4917d77cc5e1dd84001975a9d4910df50c5e7524577d43179d49151450c5e76175f30e852800075143a14a75245f5143179d4910037cc5e
noncomputable def c466trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1dd8577d975aa17615df65d6a1dd8437d975aa17610df65d6a0001d77d975a877617d465d6a85d85f51975a800077d465d6a1dd85451975aa176151465d6a00785f51975a800070df65d6a
noncomputable def c466trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2067242835306) c466trlll c466trllr
noncomputable def c466trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x48b1c00df51d801e10037d4761dd85f51451da17617d4514760001c00df51d800077d45147648b1df51451d877615145147648b1d451451d801e15145147685d85451451d801e17d451476
noncomputable def c466trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85d85f5df51d800075145148648b1df5df51d801e17d77d4761dd85f5df51d877615177d47685d8545df51d922c75177d47685d8400df51d800075177d4760078545df51d800077d77d476
noncomputable def c466trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 131258499191926) c466trlrl c466trlrr
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31428252790) c466trll c466trlr
noncomputable def c466trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2c77577d45218785d5df514867617437d4521800075df514860077577d4521801dd0df514862c77437d45219d85d514514862c77545145218785d514514860001c37d45218785d0df51486
noncomputable def c466trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85d8437cc68ec77615df31a3b1dd85f50c68ee17617d431a3b1dd8437cc68ee176100031a3b1dd85450c68ec00070000d21748b1c0000200cb1dd000012171dd84000c68ee176151431a3b
noncomputable def c466trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 519370496611462) c466trrll c466trrlr
noncomputable def c466trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x775f514499c785d7d451267007754514499c785d51451267761754514499c00070df51a530001d77d4694c000751451a5300785451468ec01e17d451a3b0001df514694dd85d00001267
noncomputable def c466trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x775f5df499dd85d7d77d2677617400df499c01dd5177d2677617545df499c785d5df512677617577d4499dd85d0df512670077437d4499c785d0df512670077577d4499c01dd0037d267
noncomputable def c466trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 519371021947495) c466trrrl c466trrrr
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 588656908900923) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2050062881926) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132342920487242) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x7d77d45df0037d77d70df5df5175145d77d40df51f5145145177cc0df31f50c51430000c0000c0000), (unpackWindows 14 3 6 0x85d84776100785d85d1e174b1dd0077617521dd4801d21d22d22c70001c0000), c466t⟩
theorem c466tllll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllll.values = true := by
  decide +kernel
theorem c466tlllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlllr.values = true := by
  decide +kernel
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588590911838032) c466tllll c466tlllr (by decide +kernel) c466tllll_closed c466tlllr_closed
theorem c466tllrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllrl.values = true := by
  decide +kernel
theorem c466tllrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllrr.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 195562745945929) c466tllrl c466tllrr (by decide +kernel) c466tllrl_closed c466tllrr_closed
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 131195647414652) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrll.values = true := by
  decide +kernel
theorem c466tlrlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrlr.values = true := by
  decide +kernel
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132329518733649) c466tlrll c466tlrlr (by decide +kernel) c466tlrll_closed c466tlrlr_closed
theorem c466tlrrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrrl.values = true := by
  decide +kernel
theorem c466tlrrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrrr.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588591142211142) c466tlrrl c466tlrrr (by decide +kernel) c466tlrrl_closed c466tlrrr_closed
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128140583441438) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132341061508937) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlll.values = true := by
  decide +kernel
theorem c466trllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trllr.values = true := by
  decide +kernel
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2067242835306) c466trlll c466trllr (by decide +kernel) c466trlll_closed c466trllr_closed
theorem c466trlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlrl.values = true := by
  decide +kernel
theorem c466trlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlrr.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 131258499191926) c466trlrl c466trlrr (by decide +kernel) c466trlrl_closed c466trlrr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31428252790) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrll.values = true := by
  decide +kernel
theorem c466trrlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrlr.values = true := by
  decide +kernel
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 519370496611462) c466trrll c466trrlr (by decide +kernel) c466trrll_closed c466trrlr_closed
theorem c466trrrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrrl.values = true := by
  decide +kernel
theorem c466trrrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrrr.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 519371021947495) c466trrrl c466trrrr (by decide +kernel) c466trrrl_closed c466trrrr_closed
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588656908900923) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2050062881926) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132342920487242) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1439047477
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c703cc3f33fcc3c03f000c303003c33f0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8c3233cbcf2cfc4ff133c7cf10fc7ff1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0ffcef00c3030f3b3ceffc8c0e3338fce
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30f003f00ff03cf0f
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1451847477
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc32f3c4c3233c80f1c3c703c00c3030c0c4cf1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc033ffbffef03fcfe0ffbc3e3fcbff233fb3fe
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1455047477
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cf1f3c4c32c0c40f100c3030c0f30f1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffef00fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1461447477
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f13fff3fffcf00c4cffc0fff0c03c000c3c03003ff33ffc
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0c33cf3fefcff8f00300fc833fecc0c8f0f2fc3cb33fe
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1467847477
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f230c8cf1f3c4cf203c73fcc0c703c00c3030c3f30f1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef00cccfcff8cfe0ff80feffc8c3ec3f8ffe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1471047477
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c400f1c0ff0c3fcf0ff000fcc03f0003c000c3c030300f003fc
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20c0f803f2c0fc8c3f2cc0c8f0f23c3c7f0f10c0cbf0f2
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33ff00f0033f00cf3cffbf3fecc3f833feccff8f003
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfc0f3cc3cff0f3ccfcf
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1474247477
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf300cff2ffcbc030fcb03230c80f100c303cc3c73f2
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1538247477
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc00fff2000fc03cfc8c320fc80f100c303cc3c4ff2
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1666247477
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3fc83f2cfcbff230c80f1c3c4c3c00c303cf0f3c32
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1730271477
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034c0df0370f100c303c03c400d
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333cff230c83f2cfcbff2
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1730295477
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034c3c00c003cc0f3c3c
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cff2f0c83f2cfcbff2
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
