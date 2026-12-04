import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1105M : Machine 4 := unpackMachine4 395517537
noncomputable def c1105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x1469380000cf911ba84e000033e440a2899d4254e8f00000a54ea12a2800002ad78aca8a028a26f15953a3c0000003226068500000044c0d0600000003c4a341801c0a0e00000060000000000000180028a0e00000060000000151e20180000000b5e251a14
noncomputable def c1105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x18a86e0cfc376a06489bbb830dda819226e0cfc376a050dd44377061a7051a7d0ddc1869c2ea1b833f0dda81137500019f869c50dd400067e1a70005140cfc35e68001452b2a7509300000aed6bc4a5c0a28d00067e1a71137510ddc1869c
noncomputable def c1105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89370931315276) c1105tlll c1105tllr
noncomputable def c1105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0xa28d3b830d7be000000000030a012ea22032261ab818a888ed6bc6ac8648a2032261ab818a8880c8986ae0648a23b5af1ab20d3e4f061bb82b4001453b5af15b10d3e4e7e1bb82b462a1bbb830dda81ba84e7e1bb82b46ea13c186ee0ad0ba888ed6bc6ac8
noncomputable def c1105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x223245061bb5add0a5d44186ed6b74297507e1bb5add001454186bd89a6232447e1bb5add14c541f86ed6b740051400003221d88e0500000c887400000750951e1500000181a0c280400000946830a01000003c565478540000a7e1af2e29
noncomputable def c1105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16173435393) c1105tlrl c1105tlrr
noncomputable def c1105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 52502706199426720) c1105tll c1105tlr
noncomputable def c1105trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x291303450380000af128d140e5111c00000050380000a00000140e4511c00000050380000a54788140e00145000000380829750b5e356f1114c542d78d5bc445315044c356f1188c911130d5bc442975044c356f1188c912d78d5bc4623814000000e02
noncomputable def c1105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x19226e0c89850d62ea1b83226143580052e0cfc350be2ea2200000dc1f828a34ed6bc7c960a298bb830d42f913750001914e6250dd4000645398800514b5e253436001452b2a3c9888005140c89834360a28d00064539899228800003707e
noncomputable def c1105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89370930390562) c1105trll c1105trlr
noncomputable def c1105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x18a8887e1bb6506648a24186ed941851a7d0ddad4ef244dd44376b53bc9437510ddad4ef2648a21f86ed9419444640cfc344ee451193b830d13b98a86eed6bc50d66489bbb5af14358ba86eed6bc50d645119033f0d13b944464ee0c344ee
noncomputable def c1105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x52f0ddad78a30a298c376b5e28d144650ddad788b4511c000644c0ad4447000191302b511194376b5e22c0000084a8f1003000002b2a3c400e232450ddc1890e88c9100067e2438297500019f890e14c5443770624380000a00191302b
noncomputable def c1105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 111051294520337670) c1105trrl c1105trrr
noncomputable def c1105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 111049440820220118) c1105trl c1105trr
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 23385583170312925) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0x77061833f0e1bb82ed6bc830dd9f86ee1bb5ab5e2b5af12953a840033eaca9d4254e832261e2b2a75095000c8ab2a3d0951ef128d22606951e200000600000), (unpackWindows 23 3 7 0x315110ba888c91441469f2888e114470c54372ea1bb244dd444648a2320a298a86ea113750298a80a5d444648828a340029788e05000a280000a00000), c1105t⟩
theorem c1105tlll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlll.values = true := by
  decide +kernel
theorem c1105tllr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tllr.values = true := by
  decide +kernel
theorem c1105tll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89370931315276) c1105tlll c1105tllr (by decide +kernel) c1105tlll_closed c1105tllr_closed
theorem c1105tlrl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlrl.values = true := by
  decide +kernel
theorem c1105tlrr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlrr.values = true := by
  decide +kernel
theorem c1105tlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16173435393) c1105tlrl c1105tlrr (by decide +kernel) c1105tlrl_closed c1105tlrr_closed
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 52502706199426720) c1105tll c1105tlr (by decide +kernel) c1105tll_closed c1105tlr_closed
theorem c1105trll_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trll.values = true := by
  decide +kernel
theorem c1105trlr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trlr.values = true := by
  decide +kernel
theorem c1105trl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89370930390562) c1105trll c1105trlr (by decide +kernel) c1105trll_closed c1105trlr_closed
theorem c1105trrl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trrl.values = true := by
  decide +kernel
theorem c1105trrr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trrr.values = true := by
  decide +kernel
theorem c1105trr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 111051294520337670) c1105trrl c1105trrr (by decide +kernel) c1105trrl_closed c1105trrr_closed
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 111049440820220118) c1105trl c1105trr (by decide +kernel) c1105trl_closed c1105trr_closed
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 23385583170312925) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 395517557
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdcfff000f1033c730fc000c3303003cf333fc
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c3f0e0cf0ccff233ff4c03230fc8300e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 395517577
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ce80038cc0000000ca068ca0e7abb0000e39e96f328e80038cc000039e9e5000a0e7abb000000000600a838000180620e000060328a0e7abb0
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28c4000038200013d3ce091464f57cd165193d5f344054000038246513d5f3459944f57cd1a310000e6740004f57cd106513d5f3441464f57cd1
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548593053) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1940073eea465001cfba800c8e7a45eca3239e917a8cc8e7a45e002839e98bb28a000364645180001039946000040e00013d2e87a8ca0003646
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11460073d23651801cf48d9460071a76000a01cf48c1460073d23665001c69d81460071a76051801cfba81940071a76465001c69d91460071a76
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1757715840746) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf401cc0018000), (unpackWindows 16 3 5 0xa333946400cd194ca280051946228c0518cca11940328a31002a00028000), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548593053) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1757715840746) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 459517277
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb6e39d1b06f0b8e746c1bc14000e6740000e747950154000e67405b8e746c10000000ca06edb800384cbc2e000e1320a3800018000000000600aa38000180016e39d20f000051e8281
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6de001ce8ae1780073a2b000a01ce8acb780073bd200013a3d00cb780073a2b6dda01cef48002ce8fba22dda01cef49b78000050ebc140000e08002800050e85e0000143a1768073bd2
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7400e73a3c0018000), (unpackWindows 13 3 5 0x5e17bb6e02de17836f02de10bb5b7696edbc1402a80028000), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 459517337
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc400f13f030f00c0f030ff0c0003333f0cffc33c30000c33030cfcc0300c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30ff0c3c0e0f3c8300e0330ccc3233cc8cffd303f4ccfd300c830f2
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 459517377
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f40331003c40f3dcffc0f00c000c33030ccfc0ff0c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc30f0380cc30cf0c3cf2300c8cf320c3c8300e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 459517537
noncomputable def c1111tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa60e75cb053193abf2c18c64eafcb02a993abf2c19b54eafcb0ded53abf2c36a64eafcb02ed53abf2c0000727579401553abf2c18a3800018000000000600aa3800018000013abc6015b54eafcb0
noncomputable def c1111tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x633601cebf0002df93afc631801cebf18c60e757ec531801cebf14cd8073afcda9839d5fb19bf80039dc2a9839d5fb005f8efc9c4531839d72c18c60e75cb0633e000e7714c60e757ec
noncomputable def c1111tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755427191984) c1111tlll c1111tllr
noncomputable def c1111tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bdd5f9da956f757e76a59bdd5f9da9633757e76a76add5f9da9533757e76a4bbdd5f9da9017757e76a58c50003b9d000b57e76a40000efc8950001578ca0400072282810154000ee74aadd5f9da9
noncomputable def c1111tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xded53ae76c4aa64eb9db156d53ae76c40554eb9db12ed53ae76c59b54eb9db1531957e76c4aa655f9db1da9957e76c59b555f9db12ed557e76c55b555f9db1ded557e76c58c655f9db1
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907166129) c1111tlrl c1111tlrr
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1111tll c1111tlr
noncomputable def c1111trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbb50e7563e000b7e47e880550e7563e63180001438002800050e53180001438002ceaf50e01540000e094c60efcdb163183bf36c4aa60efcdb153193ae76c58c64eb9db1da983bf36c58c50000382
noncomputable def c1111trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66d401cd958aa6007365653183bf19394c6000364eda983bf19395b50073656ded5c9d58f95b5727563e66d5c9d58f8055727563e66d439d58fb7b50e7563e2ed5c9d58fb6a6000364e
noncomputable def c1111trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491710989886) c1111trll c1111trlr
noncomputable def c1111trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdef73abd598aad8e7556656f73abd5998cdceaf5662ef73abd5999bdceaf566dab73abd59805dceaf5662ab73abd598aa65f9365656d57e4d9599b55f93656da997e4d9594cdceaf566
noncomputable def c1111trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x531801df8ad8c60077e2b00017e4500d4cd8077ff2633601dffc80028077e2b531801dffc94cdf2755666337c9d5598aadf275566533639d55998cd8e75566dab7c9d55998c60077ff2
noncomputable def c1111trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757440456038) c1111trrl c1111trrr
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755412502102) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755494579633) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77e0077e4ea39d6fc98073bf233abc0018000), (unpackWindows 21 3 5 0x6f7b66f6adecbbdb19b5337b56caad80bb6318a6336a6154cded4cda95b5176a631402a80028000), c1111t⟩
theorem c1111tlll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlll.values = true := by
  decide +kernel
theorem c1111tllr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tllr.values = true := by
  decide +kernel
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755427191984) c1111tlll c1111tllr (by decide +kernel) c1111tlll_closed c1111tllr_closed
theorem c1111tlrl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlrl.values = true := by
  decide +kernel
theorem c1111tlrr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlrr.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907166129) c1111tlrl c1111tlrr (by decide +kernel) c1111tlrl_closed c1111tlrr_closed
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trll.values = true := by
  decide +kernel
theorem c1111trlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trlr.values = true := by
  decide +kernel
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491710989886) c1111trll c1111trlr (by decide +kernel) c1111trll_closed c1111trlr_closed
theorem c1111trrl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trrl.values = true := by
  decide +kernel
theorem c1111trrr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trrr.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757440456038) c1111trrl c1111trrr (by decide +kernel) c1111trrl_closed c1111trrr_closed
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755412502102) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755494579633) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 459517577
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe78795a5f6000e3300000003281000187a0a0405d8e788bc00000000600aa38000180628e00006028cd80038cc
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f46000050ea3140000e08002800050e6518000143a97a0e78bb1a314000e67405a0e78bb1a32839e2ec40550000382
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028509) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19460071a6e652e01cf78af4b8073de22d1801c69b8b460073de2a328000d91a97a0003646016839e1918b4b8073de2
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f460073c2b000a01cf0acb460073c2b651801cf0ac002cf11a6e2d2e01c69b994b8071a6ebd2e01c69b80004f0f403
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3248606354030) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753991074) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7800e73c3c0018000), (unpackWindows 13 3 5 0x5e97652e5a5e97a519401697a31946168ca31402a80028000), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028509) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3248606354030) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753991074) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 523517237
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c700f1303c4c00c000c30030cc0c030cc
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c3c38cf0e0cf0f300e00fcb03f20c0380f0e
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 523517337
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff303ccc0cf300f0ccffc0030c0c3333cf0cfcc330f0cf0c00030cc0c00c30cccc333f0
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc303c3833c30c03803f203fc83c0e30cc8c032330c8c3fd303f4ccfd33ff4cf32
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 523517357
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf43fcc0f33033cc003c433f00ffc030f0000c330300f3c030cc
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc30c0380f0e0330c0f3200fc8c03200ff40ffd00cc80ff2
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 523517377
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd03ff400f10cf303fcc003f43ff00c0333030000c030300cfc030cc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc300c380f0e00f0c0ff20003800f2300c80f3200fc8300e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 523517477
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f03f4c032f00c800f1c03c430fc000c33030cc3f0c0fd
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c33cf0c3f0ecfc3833c3c3c38cf0e0c038f00e03c3bcf0e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 523517557
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd0cff03ffc003c43ff0000c330300cfc030fc
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c0380f0e0cf0c03f203ff4c03203cc80ff2
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 523517577
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd000c800fd0fff000f1303f43ff00c3f33030000c030300cfc033fc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc300f380fce00f0c300e03c380ff203cc803f20003800ce
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 1867517217
noncomputable def c1120tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x5957d58071939a560005a06958071981a5601c643355380000000c0081c00030000a0cd54e0058e69580
noncomputable def c1120tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2570d55f650007d59565170d55f6589c3557d94000d55129000003140452000cd1d4880033474001a56559
noncomputable def c1120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 121959339392) c1120tlll c1120tllr
noncomputable def c1120tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c4800080e1480001c09220000702005000203a271f55f6589c6957d96571a55f6545c7d57d96571f55f65
noncomputable def c1120tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x72255f7159c8a069c5602581a7159c88e69c5689c00348d8044335c567220cd7158094e69c56
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74893546038) c1120tlrl c1120tlrr
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74921107301) c1120tll c1120tlr
noncomputable def c1120trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2271a5627e95c7e065aa270d5627e95c35589fa571a8196a89c34e65aa570d3996a89c6a065aa271f8196a
noncomputable def c1120trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x45c34e692c001a816470007e0591c014334e2389c7d589fa571f5627e00034e285dc48334e23
noncomputable def c1120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160820454014) c1120trll c1120trlr
noncomputable def c1120trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1c8957e07372281a81cc09606a07301155f81cc094e6a07395c34e692c044e6a07372239a81cc04606a073
noncomputable def c1120trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x7e05a5e571f81a8b0006a05a5d171f81a8b45c6a06a2e271a81a8b95c6a06a2e271f81a8b
noncomputable def c1120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2505564275) c1120trrl c1120trrr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 147921803851) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2505563222) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7e06a055f81a39a7d569535534e0cd003000), (unpackWindows 11 2 6 0x2572295c89c45c712011488148005000), c1120t⟩
theorem c1120tlll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlll.values = true := by
  decide +kernel
theorem c1120tllr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tllr.values = true := by
  decide +kernel
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 121959339392) c1120tlll c1120tllr (by decide +kernel) c1120tlll_closed c1120tllr_closed
theorem c1120tlrl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlrl.values = true := by
  decide +kernel
theorem c1120tlrr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlrr.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74893546038) c1120tlrl c1120tlrr (by decide +kernel) c1120tlrl_closed c1120tlrr_closed
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74921107301) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trll_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trll.values = true := by
  decide +kernel
theorem c1120trlr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trlr.values = true := by
  decide +kernel
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160820454014) c1120trll c1120trlr (by decide +kernel) c1120trll_closed c1120trlr_closed
theorem c1120trrl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trrl.values = true := by
  decide +kernel
theorem c1120trrr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trrr.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2505564275) c1120trrl c1120trrr (by decide +kernel) c1120trrl_closed c1120trrr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 147921803851) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2505563222) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 8267517217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdccfc33ff0003c73c30000c33030030c33f30
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03833c30ff0ccf3233ff4c032330c8300e
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 10827517217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f4cffd003c4c0fd033f73f30ccfc33c30000c330300fcc33ff0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f0f03c0c03c30cf0c3c0e0000ccf32030c8cc320c0380c03
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 14667517217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f40ffdcffc000f1303f433f0ccfc33c30000c33030cfcc03ff0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f3f03c0c33c303f0c3c0e0000ccf32300c8cc320c0380c03
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 715517237
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3303b0fdc0c83f3c3c7ccc03c700c00c0c3033300fd
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 715517277
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc0ec0cb00e0fcf0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 715517337
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c330fccc0cc333ff0030303f0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c038c33233cc83c0e300c8c3fd33ff4c0fd3ff3000f1333f4cc32
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 715517377
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccf0e0fcf3f3303830ec3c800ec03b30e
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 715517477
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f03b03230383f303f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 715517537
noncomputable def c1129tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b80037c452ae000df12a850df99a8429437e66a14a50df99a80000fcb46000000df969400000000600a838000180520e0000600a850df99a8
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a14fcceaa40543f33aa94550fcceaa55543f33aa90001968ca04054000389d429401bf3714a5006fcdc0000000ca054a4000389d
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671546588) c1129tll c1129tlr
noncomputable def c1129trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa14000d4f94a5000040e000afcb50380540df953652900000e08002800040e4294fcceaa54a53f33aa901500000e090a5000040e
noncomputable def c1129trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x529401c6e8ca85006f566000a01c6e8d0a50071ba352aa37e5139154006f5662a2a37e513aa8a8df944e42aa37e5139554006f566
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803491646) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2921986210473) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf900defcb40018000), (unpackWindows 14 3 5 0x14aaa155aa2a54554a5214aaa14542955422a8529002a00028000), c1129t⟩
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tll.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tlr.values = true := by
  decide +kernel
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671546588) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trl.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trr.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803491646) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2921986210473) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 715517577
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f383f3cfcc3ce30380cec33b3ce
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 4619517217
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f4032c3c40fd00c0c3003c70fd
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcc3cfcf3c3f330380cec33b3f3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 5899517217
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c3030c40fd
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 17419517217
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032c038cfdf3f4032c3c40fd00c0c3003c70fd
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff3333bcce0fcfff3
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 18699517217
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c30f0c40fd
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 22539517217
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbffd00cb3fd33f7cfd0ff4ffd
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf3b0cec038c0e0338cce
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 843517217
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcce3038cce0fcf032c3f4032c3c403030c00f103f700e
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 3467517217
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c8cfd03f70fdf3f40f1c3c7c3000c0c30c0c703d
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 4747517217
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f330383f33fcf032c3f4032c3c403030c00f103f700e
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 16267517217
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfccc0e0fccff3c3f7c3d03f40f100c0c30c3c7032
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 17547517217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfc0e0fccff3c0c80fdc3f40f100c0c30c3c4c0e
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 22667517217
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03b032003bffd0ff73fd3ff4032
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf38fceff3bcce033b0ce33383ce
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 23947517217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038032c0c800ec3c40fd00c0c3003c70fd
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffcfccff333fcfcec3383cecf383f3
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
