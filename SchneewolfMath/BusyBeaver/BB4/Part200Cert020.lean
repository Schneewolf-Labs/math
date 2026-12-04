import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1652M : Machine 4 := unpackMachine4 14851079477
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc03f203fcc30ff3c0c800f10cf34f03c000c3303cfc0f3f032
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 14851079537
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff0cffc0cff003fc30ff333fc0c3f3303c303f00ff0000c033f00ffc330fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc0ff3303fcc3ff00fc80fcd0ff340ff1cfff000f10cf340ff2
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14851079557
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccd03370cdf3340f13ff3ffc33f003030c0c3cf3f30f1
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0ffc0fc0ff0fffff3cfccff3ffc83f2cfc8ff20fcc03f
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 14851079597
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdc3370f10334ccdfff3cfc3ff0c3c00c0c3033f00f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ffffcf3f33fcfff2cfc8ff20fcc03f
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 16150279217
noncomputable def c1656tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44a6c01624ce113914d58933844e4401624ce11391005793386ce44015e4ce1b391005893386ce45355e4ca095910057932844e45355e4ca11391005793280000000000c0000004d5783006ce44015e4ca095914d579328
noncomputable def c1656tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3913856624e00a6ce159893803912996624dc0e44a559893705912956624dc1644a659893705912856624dc000094d5893583912856624dc1b3916598933844a6d35624ce113916598933844a6d96624ce0000055989370
noncomputable def c1656tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478911625990968) c1656tllll c1656tlllr
noncomputable def c1656tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x256440000283495914d578a0d0000157831405b39100000501000000003140400006624c50144e2400001404a6ce6598938044a24000014040256559893803913956624e00a6ce559893803913996624e01139100000501
noncomputable def c1656tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29b3857938114025615e4e04544a6d989354e513916624d5396ce45989354e4e44e15e4e0456ce45989354a400005624dc2544e45989354a400097831561d6ce440000385400090031561d0002624c5587495916624d529
noncomputable def c1656tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 302988467899925) c1656tllrl c1656tllrr
noncomputable def c1656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2568752763776) c1656tlll c1656tllr
noncomputable def c1656tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce4556622934959155988a4d2564456622935139115988a4d6ce4456622935139155988a4d3913998938114e44e5624e04529b3958938114e44e1624e04529b3957938114025655e4e04529b3858938114a6ce6624e045
noncomputable def c1656tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44e4401593995b39100564e656ce4624d53995129b00014e6544e4624d53995129b89354e6544e4400053995129b6624ce55000259893556513916624ce556ce4596622934959165988a4d6ce4598933955b39100014e65
noncomputable def c1656tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 302990172392013) c1656tlrll c1656tlrlr
noncomputable def c1656tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x39128589371b5644a1624dc6d6ce4596593995129b55964e6544e4596593995129b65964e6544e4556593995b39115964e6544a6c56593995129b4d564e6544e4535593995b3914d564e6544e4456593995b39155964e65
noncomputable def c1656tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x44e3401596625b38d0056598929c3624d56624e80d0001598901c3624d56624e80d893559895a03624d565e5680d000159793a03624d565e5644a6624dc6d59129589371b4e44a6624dc6d3a034000565e4a70d00015989
noncomputable def c1656tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251007923969133) c1656tlrrl c1656tlrrr
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301931911597669) c1656tlrl c1656tlrr
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251025099644997) c1656tll c1656tlr
noncomputable def c1656trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3a03556596625138d659659896ce3556596624e80d1596598944e3556596624a70d559659896ce3456596624e80d4d56598944e3456596625b38d4d5659893a03401596625138d4d56598929c3535596624a70d15965989
noncomputable def c1656trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x25680015988d8001c4d56623644e80015988d8000089355e2644a70015988d9b3a0005662365912800057898000089314702391280005789800000031470229c3596596624e80d6596598900001e0c51c08e44e00015e26
noncomputable def c1656trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478894852823433) c1656trlll c1656trllr
noncomputable def c1656trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce81565988d8e44e6596623644a71565988d8e44e5596623629b39565988d913a05596623644e80565988d8a6ce1596623644a70565988d895a04d56623644e81355988d9b3a04d56623639138565988d9b3a015966236
noncomputable def c1656trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3147240c00004c51c903591280000240ce44a89355e6e5912a24d579b8e44e0000090329b3a24d58918a6ce000162463913a24d58919b3a06596623644a71965988d913a0659662363913800058918025689356246
noncomputable def c1656trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183405397828150) c1656trlrl c1656trlrr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937498415670) c1656trll c1656trlr
noncomputable def c1656trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6ce800162353c001c4d588d4f44a700162353db3a04d578d4f25681355e353d13a000588d4f25680015e353d13a000578d4f6ce80015e353c025655e0d11729b380000445c02560000d117009599893445d13a04d578d4f
noncomputable def c1656trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x391399662353ca6ce65988d4f44e815662353ca6ce55988d4f44a715662353db3a055988d4f6ce805662353d129c15988d4f44e805662353ce44e15988d4f44e813562353db3a04d588d4f29b385662353ce44e55988d4f
noncomputable def c1656trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937498557775) c1656trrll c1656trrlr
noncomputable def c1656trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x391385659459ca6ce15965167391393559459ce44e0056516729b380159459ca6ce4d5651673913a24d5459ce44e0001516729b380005459ce44e6624d15744e819662353db3a065988d4f29b399893455ca6ce89355167
noncomputable def c1656trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3912996596e2d644a65965b8b3912956596e2ce44a15965b8b5912856596e2d644a55965b8b3912935596e2ce44a00565b8b5912801596e2ca6ce6596516729b395659459ce44e659651675912a24d56ded644a4d565b8b
noncomputable def c1656trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251025094496615) c1656trrrl c1656trrrr
noncomputable def c1656trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301937905405263) c1656trrl c1656trrr
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251023658586391) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183674282072457) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x196625598856624d58801624d578015e6596556591596535590056624d56624e24c57831400c50001557830000c0000), (unpackWindows 16 3 6 0x25681b3a044e81129c00071129b0095895916ce45139129b38e44e59128e44a000240000), c1656t⟩
theorem c1656tllll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllll.values = true := by
  decide +kernel
theorem c1656tlllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlllr.values = true := by
  decide +kernel
theorem c1656tlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478911625990968) c1656tllll c1656tlllr (by decide +kernel) c1656tllll_closed c1656tlllr_closed
theorem c1656tllrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllrl.values = true := by
  decide +kernel
theorem c1656tllrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllrr.values = true := by
  decide +kernel
theorem c1656tllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 302988467899925) c1656tllrl c1656tllrr (by decide +kernel) c1656tllrl_closed c1656tllrr_closed
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2568752763776) c1656tlll c1656tllr (by decide +kernel) c1656tlll_closed c1656tllr_closed
theorem c1656tlrll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrll.values = true := by
  decide +kernel
theorem c1656tlrlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrlr.values = true := by
  decide +kernel
theorem c1656tlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 302990172392013) c1656tlrll c1656tlrlr (by decide +kernel) c1656tlrll_closed c1656tlrlr_closed
theorem c1656tlrrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrrl.values = true := by
  decide +kernel
theorem c1656tlrrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrrr.values = true := by
  decide +kernel
theorem c1656tlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251007923969133) c1656tlrrl c1656tlrrr (by decide +kernel) c1656tlrrl_closed c1656tlrrr_closed
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301931911597669) c1656tlrl c1656tlrr (by decide +kernel) c1656tlrl_closed c1656tlrr_closed
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251025099644997) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlll.values = true := by
  decide +kernel
theorem c1656trllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trllr.values = true := by
  decide +kernel
theorem c1656trll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478894852823433) c1656trlll c1656trllr (by decide +kernel) c1656trlll_closed c1656trllr_closed
theorem c1656trlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlrl.values = true := by
  decide +kernel
theorem c1656trlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlrr.values = true := by
  decide +kernel
theorem c1656trlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183405397828150) c1656trlrl c1656trlrr (by decide +kernel) c1656trlrl_closed c1656trlrr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937498415670) c1656trll c1656trlr (by decide +kernel) c1656trll_closed c1656trlr_closed
theorem c1656trrll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrll.values = true := by
  decide +kernel
theorem c1656trrlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrlr.values = true := by
  decide +kernel
theorem c1656trrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937498557775) c1656trrll c1656trrlr (by decide +kernel) c1656trrll_closed c1656trrlr_closed
theorem c1656trrrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrrl.values = true := by
  decide +kernel
theorem c1656trrrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrrr.values = true := by
  decide +kernel
theorem c1656trrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251025094496615) c1656trrrl c1656trrrr (by decide +kernel) c1656trrrl_closed c1656trrrr_closed
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301937905405263) c1656trrl c1656trrr (by decide +kernel) c1656trrl_closed c1656trrr_closed
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251023658586391) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183674282072457) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 16182279217
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1c03c7300d3cfc3f3f0000c033f0ccfc33031
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff37cfcd0ff373fcd03f370fcdccf34f3cdfcf34cfcd
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff3f3fccc03303fcf0ff3f0fc8c0fe00fcb03f230fcbc0fe
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ff300fcc0ffcffccfff3fffcfc0ff
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 17446279217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fcc0ff00fcb303e03fcf30cd0cf3400f1000c0f0300c3373032
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 21251079217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fc83f303fc3cd0fc4ccd3fc003033c03f003c4fcd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 22550279217
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3f34ff133340f100c033033c43f2
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 22582279217
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f33343f13fc40f100c03f033c4fcd
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 23811079217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0fcf03fc3fccf20fc8ccd00c00f13f34ff2
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 25110279217
noncomputable def c1663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330dccc3400f1cc037f00d3ccc3f330000c03330cccc33031
noncomputable def c1663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd00fcb3ccd3f337fccd33337cccdfcc34f0cd033343ccd
noncomputable def c1663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1663tll c1663tlr
noncomputable def c1663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf30f3cff0f3033ccccf3303cfc0f3f0338c033f00ccf0f3
noncomputable def c1663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33f303fc033fc0cfcc33fccfcc0ff33f3cffcf30cfcfc03f
noncomputable def c1663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1663trl c1663trr
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1663t⟩
theorem c1663tll_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tll.values = true := by
  decide +kernel
theorem c1663tlr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tlr.values = true := by
  decide +kernel
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1663tll c1663tlr (by decide +kernel) c1663tll_closed c1663tlr_closed
theorem c1663trl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trl.values = true := by
  decide +kernel
theorem c1663trr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trr.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1663trl c1663trr (by decide +kernel) c1663trl_closed c1663trr_closed
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 25142279217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f23ff37ffcdfcf3433cd3cf343fcd3c33400f1fc037f3f0000c0f3f0cc0c7f0cd
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fff03fcc3fff00fcfff3fffccc0ff03fccf3f3fcfcff0f3f00ccf0f30cfcc3ff3
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 774295297
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0ce3f343f200cc0f1303430c00c000c30c4ccd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 806295297
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0343031cc0c400f1cc030030c000c0000c0c0300f0c
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3300cc00f300fccc0fe0cf3403f2003f80033
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 774295497
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f00d03cf0f031fc0c7f03c0ccf3c03c000c0c03c3c0f3333c
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcf3033fc0ccf0f3cc338f0ce0cf3403f20c33bf0ce
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 777495497
noncomputable def c1668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc0c3cf0f033000c0c30f0c0f30
noncomputable def c1668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dffc700df0340f1fcf3c31fcc7cf1
noncomputable def c1668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1668tll c1668tlr
noncomputable def c1668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3f37fcd0fcbccd03370cd33373cd
noncomputable def c1668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcff333f3bfcef0cccf3
noncomputable def c1668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1668trl c1668trr
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tll_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tll.values = true := by
  decide +kernel
theorem c1668tlr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tlr.values = true := by
  decide +kernel
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1668tll c1668tlr (by decide +kernel) c1668tll_closed c1668tlr_closed
theorem c1668trl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trl.values = true := by
  decide +kernel
theorem c1668trr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trr.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1668trl c1668trr (by decide +kernel) c1668trl_closed c1668trr_closed
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 790295497
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c7c0d0cf0f3c00c0c3cf0f3f3c
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3f33bc33ff343f23338cf3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 793495497
noncomputable def c1670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c003c30f033c
noncomputable def c1670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d03c7cf1ffc430d
noncomputable def c1670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1670tll c1670tlr
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf33ccff33f3ccc333f3bfce3338fcdff343f2f33bc33
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tll_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tll.values = true := by
  decide +kernel
theorem c1670tlr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tlr.values = true := by
  decide +kernel
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1670tll c1670tlr (by decide +kernel) c1670tll_closed c1670tlr_closed
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 796695497
noncomputable def c1671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf0c7f31f0f033c00c003c30f0f3c
noncomputable def c1671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbccd3f37fcd3c37f0dffc4c0df034ccd
noncomputable def c1671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1671tll c1671tlr
noncomputable def c1671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce0c38f0e0038c0ef03bf0e
noncomputable def c1671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3f0ccf33fccccf3
noncomputable def c1671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1671trl c1671trr
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671tll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tll.values = true := by
  decide +kernel
theorem c1671tlr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tlr.values = true := by
  decide +kernel
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1671tll c1671tlr (by decide +kernel) c1671tll_closed c1671tlr_closed
theorem c1671trl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trl.values = true := by
  decide +kernel
theorem c1671trr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trr.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1671trl c1671trr (by decide +kernel) c1671trl_closed c1671trr_closed
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 806295497
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c7c0d0cf0f3c00c0c3cf0f3f3c
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3f3fbc33ff343f233f8cf3
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 825495497
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf037f0df3c7f3103c7ff1fcf033c3cf0c3c00c0330f0f3c31
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cfc33fccfcf33ff8cfef3fbfcd0f34fcd0fcbffe
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 828695497
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334fcd03c7c0d3334f3cfcf3c3c00c0c3c0cf3c31
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccffefffbcfe0fc8cfe0ffbc33
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 2063911217
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc00f00cc30e03380f30fc8ccd3f340f100c0c31303400e
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 14895911217
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3f37fcd0fcbc0d3337c3100c3c3003c7ccd
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3f0ffcf30fccff3f3fbc333cfbf3e33f8cf3
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 2051135237
noncomputable def c1677tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cc30f30f0ccfc33003ccf003000cc000c300300003300cc
noncomputable def c1677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f3fdfcff403f2f03c433fd003c700f1303c733fd
noncomputable def c1677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1677tll c1677tlr
noncomputable def c1677trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0ff333fcfcff33cfcbf3f2f0fc833f2ccfc80ff3
noncomputable def c1677trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3ffcffff303f3fcfcf
noncomputable def c1677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1677trl c1677trr
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1677t⟩
theorem c1677tll_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tll.values = true := by
  decide +kernel
theorem c1677tlr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tlr.values = true := by
  decide +kernel
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1677tll c1677tlr (by decide +kernel) c1677tll_closed c1677tlr_closed
theorem c1677trl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trl.values = true := by
  decide +kernel
theorem c1677trr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677trr.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1677trl c1677trr (by decide +kernel) c1677trl_closed c1677trr_closed
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 3331135237
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1303c4f0ccfc33000f1f003030cc000c300303003330cc
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f3fdfcff403f2f0ff433fd00ff703fd30ff733fd
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf0ff333fcfcff33cfcbf3f2f0fc833f2ccfc80ff3
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3ffcffff303f3fcfcf
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 8451135237
noncomputable def c1679tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xcac0d3a1500413571580005564092ca000da4c8eb0036932868000a0cada0002831a280003000000000c00c280003003cc000283093c00cc14
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1dc937ecc40000031404fc9356cc47724d5b310fc937ecc4b2e4dfc6421755c729c24f7f1c9932b034e87ccac7e4ba32175fc729c
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39684174436) c1679tll c1679tlr
noncomputable def c1679trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x314702000c591c0b2b1fc67b93e1c677755d8719ddd5ada0034ca40015c5941009c593c74f3000d329a1a0034ca6c8c34eb7d
noncomputable def c1679trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x93e7d61cb85d9f5872c02535563fcac4df8e8ec8d37e4af772c67d6c800051c903b280d37daa3ac34df6a3f2c67d6c800191c903
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39664801074) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 607211293) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0x7f1571c674dfc594d50d30c5003000), (unpackWindows 15 2 6 0x7723f2cac8ebb28b237613e185dadaa1a24f3cc009000), c1679t⟩
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tll.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tlr.values = true := by
  decide +kernel
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39684174436) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trl.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trr.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39664801074) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 607211293) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 9731135237
noncomputable def c1680tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x151d80039348ee4000143009d8003914aab0000e4d1589000050c000000006031250000180dc9400006013b9000050c
noncomputable def c1680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7dba9400000032810012019767400a8daf57c555401b70f000e8daffd8aaba36bff62aaa8daf57c
noncomputable def c1680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91536940092) c1680tll c1680tlr
noncomputable def c1680trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5554d7febd400035ffaf50554d7febd415535f6ec54ee4000daa63b900036a9aaa201b76f555535f6ec5
noncomputable def c1680trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaa236bedbd5550daf8e3001236bedbc0000ca7483aab001b5f2809d806d7ca547601b5f281550daf8e3
noncomputable def c1680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1680trl c1680trr
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479884682921) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x2a3b02775562aaa80158ee49dc9589555155540aa80048000), c1680t⟩
theorem c1680tll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tll.values = true := by
  decide +kernel
theorem c1680tlr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlr.values = true := by
  decide +kernel
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91536940092) c1680tll c1680tlr (by decide +kernel) c1680tll_closed c1680tlr_closed
theorem c1680trl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trl.values = true := by
  decide +kernel
theorem c1680trr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trr.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1680trl c1680trr (by decide +kernel) c1680trl_closed c1680trr_closed
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479884682921) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 14851135237
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff733fdc03c7f3cc003c7c0f1fc333c0cc3c333000c000c30030f0030f3cc
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0fffcfff3fffcf3fffc3fcff3f203fcfc3f200fcb03f23cfcbcff3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 16131135237
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff400f1f03c4f0cc000c30030f0033f0cc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3f2fcff403f23cfc80ff3
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 21251135237
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd0dafe5406b8d7d75139ae35f5d4406b801b6cf35cb0003934e472000e4d39ae006db3c0272000e451399000050c8e640001433325000018000000000602d250000180e5a4000143000035f5d24
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35c88dafae7e6b836be36c0048dafae70000329d20c09c806d7cae47201b5f281ae0daf8db00000194e0a39900036a9d72201b72f796900036a90000000ca040048065c9d4e64000daa75cb006d7ca
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697175887444) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x735c06b9ae6800d72390273ae5a3992732e5a5ae440048000), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697175887444) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 22531135237
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x48065c9ddf3636bf9500000003281e6f801b6cf391c800393406f801b6cf000d8dafe540272000e451399000050c8e640001433325000018000000000602d250000180e5a400014337cb0003934
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37c88dafae7e6f836be36c0048dafae70000329d20c09c806d7cae47201b5f281be0daf8db00000194e081be35f5dc5e6f8d7d771639900036a9e5a4000daa539900036a9df2201b72f77cb006d7ca
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56581541) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x737c06f9be6c00df2390273be5a3992732e5a5be440048000), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56581541) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 25091135237
noncomputable def c1685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cc00f3300ccf0330f0ccc0033c00c000c300300003000cc
noncomputable def c1685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1f03c4ffccfff3000f103f330fccf0f30f3ccfcf33cfcc
noncomputable def c1685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1685tll c1685tlr
noncomputable def c1685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f203fcf03f2f0fc8f3f2cfff7fffdccff7f3fd0fff403f2
noncomputable def c1685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc3fffcfffcffff03fff0ffff3fccfff3fffcfcfff
noncomputable def c1685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c1685trl c1685trr
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1685t⟩
theorem c1685tll_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tll.values = true := by
  decide +kernel
theorem c1685tlr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tlr.values = true := by
  decide +kernel
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1685tll c1685tlr (by decide +kernel) c1685tll_closed c1685tlr_closed
theorem c1685trl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trl.values = true := by
  decide +kernel
theorem c1685trr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trr.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c1685trl c1685trr (by decide +kernel) c1685trl_closed c1685trr_closed
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
