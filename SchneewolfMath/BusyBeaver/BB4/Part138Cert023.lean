import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2103M : Machine 4 := unpackMachine4 1986371297
noncomputable def c2103tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be201ddaa00005db7a1c01e201ddaa00f880776a801e200014322a9000050c000000006022a48000180929200006024a9000050c
noncomputable def c2103tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d2401dd4d22f8807753493e201dd4d014900775348d2401ddaa254900776a88aa401ddaa24a900776a8052401ddaa00f88077534
noncomputable def c2103tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540607862440) c2103tlll c2103tllr
noncomputable def c2103tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x952576de8f24a95db7a3c052576de8f23495db7a3c8be376de8f24f8ddb7a3c000176de8f0078ddb7a3c03e376de8f22a95db7a3c
noncomputable def c2103tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa49e3bb6f14f178eedbc57c5e3bb6f155278eedbc5a494000ee940038eedbc53c54000ee95f150003ba55494000ee940078eedbc5
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2103tlrl c2103tlrr
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562216916276) c2103tll c2103tlr
noncomputable def c2103trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e376e1ea952a0eedc49a4a83bb7124000006438200283bb7124f1a0eedc497c543bb71255250eedc49a4943bb7125f1a0eedc49
noncomputable def c2103trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e376e1f4a5495db87aa000176e1f48078ddb87d292a576e1ea81495db87aa8be376e1eaa4f8ddb87aa8aa576e1eaa3495db87aa
noncomputable def c2103trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66804484010) c2103trll c2103trlr
noncomputable def c2103trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c54000e57cf1500004835494000120c0038003893052576e1f4a3495db87d293e376e1f4a2a95db87d292a576e1f4a5495db87d2
noncomputable def c2103trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa49e3bb638cf178eed8e37c5e3bb638d5278eed8e354a83bb657e92a0eed95f00283bb657cf1a0eed95f7c683bb657c0078eed8e3
noncomputable def c2103trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2827430672735) c2103trrl c2103trrr
noncomputable def c2103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403266693074) c2103trl c2103trr
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036444949577) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bb40018000), (unpackWindows 25 3 5 0x525454a8f8d0f1a001495251a4814949528aa527c62f881f101e3493d527be2f3c5e003e9252a4a7c5478a80038000), c2103t⟩
theorem c2103tlll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlll.values = true := by
  decide +kernel
theorem c2103tllr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tllr.values = true := by
  decide +kernel
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540607862440) c2103tlll c2103tllr (by decide +kernel) c2103tlll_closed c2103tllr_closed
theorem c2103tlrl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlrl.values = true := by
  decide +kernel
theorem c2103tlrr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlrr.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2103tlrl c2103tlrr (by decide +kernel) c2103tlrl_closed c2103tlrr_closed
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562216916276) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103trll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trll.values = true := by
  decide +kernel
theorem c2103trlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trlr.values = true := by
  decide +kernel
theorem c2103trl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66804484010) c2103trll c2103trlr (by decide +kernel) c2103trll_closed c2103trlr_closed
theorem c2103trrl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trrl.values = true := by
  decide +kernel
theorem c2103trrr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trrr.values = true := by
  decide +kernel
theorem c2103trr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2827430672735) c2103trrl c2103trrr (by decide +kernel) c2103trrl_closed c2103trrr_closed
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403266693074) c2103trl c2103trr (by decide +kernel) c2103trl_closed c2103trr_closed
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036444949577) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 5826371297
noncomputable def c2104tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5a801e76c276a0079db09aa801e76c291980797a8a7e601e5ea28ca0079db0046601e5ea000065f9b1c01e601e5ea28c48000180000000006026a4800018001e6000143271980797a8
noncomputable def c2104tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9c6601e55b2919807956ca5a997e6d1016a65f9b449da997e6d10119807956c9aa997e6d12919e5f9b44a7e797e6d10119e5f9b44000197e6d10079e5f9b449c6797e6d128ca65f9b44
noncomputable def c2104tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2845953203632) c2104tlll c2104tllr
noncomputable def c2104tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3cbf3340088f2fccd6518000f297f350003ca55518000f296d460003ca53cd4000f29696a65f9b7c0000000c80416a65f9b7c9aa997e6df28ca65f9b7c9da997e6df23350003ca5
noncomputable def c2104tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15460f3be5165183cef9463350f3be51b53e3cbf334f350f3be51fcd43cef946d488f2fccd553e3cbf3355488f2fccd8ce23cbf337f388f2fccd65223cbf33594f8f2fccd
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045974678733) c2104tlrl c2104tlrr
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2884473689452) c2104tll c2104tlr
noncomputable def c2104trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7e79df22aa6aa677cfb29c679df22a8079e77c8aa04679df22aa919e77c8aab52c3cef94554b0f3be51652c3cef94633b0f3be51002c3cef944f3b0f3be51fcec3cef9440000064382
noncomputable def c2104trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9da99df236a96a677c8daa3299df236a9f9e77c8da9aa99df236816a677c8da9c679df2368079e77c8da04679df236a96a677cfb205a99df3eca76a677cfb200019df236a919e77c8da
noncomputable def c2104trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803111546802) c2104trll c2104trlr
noncomputable def c2104trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cec3cbe99e33b0f2fa67b518000e99e3350003a67fcd4000e99c00b0f2fa679da801e58fc003800399305a801e58fe6aa000060f5518000120d9460000483a328000183e96a007963f
noncomputable def c2104trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x194f8f3b9f3b53e3cee7ced488f3b9f355223cee7cd9488f3b9f3553e3cee7ccf388f3b9f38ce23cee7ced4b0f2fa67552c3cbe99d94b0f2fa6700223cee7cff388f3b9f3
noncomputable def c2104trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4345180650087) c2104trrl c2104trrr
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045019231363) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3111182909009) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf3b00f23cbc0018000), (unpackWindows 35 3 5 0x16a7d94faa9fb52cca5954b7e768cec79d800b52d49da80b528ca4d54a7e748ce719823301e76a45948aa91fce319c4f388011b518ca315467e6a8cd479a80038000), c2104t⟩
theorem c2104tlll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlll.values = true := by
  decide +kernel
theorem c2104tllr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tllr.values = true := by
  decide +kernel
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2845953203632) c2104tlll c2104tllr (by decide +kernel) c2104tlll_closed c2104tllr_closed
theorem c2104tlrl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlrl.values = true := by
  decide +kernel
theorem c2104tlrr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlrr.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045974678733) c2104tlrl c2104tlrr (by decide +kernel) c2104tlrl_closed c2104tlrr_closed
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2884473689452) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trll.values = true := by
  decide +kernel
theorem c2104trlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trlr.values = true := by
  decide +kernel
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803111546802) c2104trll c2104trlr (by decide +kernel) c2104trll_closed c2104trlr_closed
theorem c2104trrl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trrl.values = true := by
  decide +kernel
theorem c2104trrr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trrr.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4345180650087) c2104trrl c2104trrr (by decide +kernel) c2104trrl_closed c2104trrr_closed
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045019231363) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3111182909009) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 8386371297
noncomputable def c2105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eab80706a8baae000143000055b591c7aae01c1aa0077800050c00000000601ea48000180ba920000601eab800050c
noncomputable def c2105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eabc1b56a8baae01d5aa0077c1b56a87aaf06d5aa007780756a8baaf06c1aa1eabd5b06a8baaf56c1aa1eab80756a8
noncomputable def c2105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107689862824) c2105tlll c2105tllr
noncomputable def c2105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77d5b053401df06c14d1eabc1b0534baaf06c14d1eab80705347aaf56d5aa2eabd5b56a801de01c14d2eab8070534
noncomputable def c2105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156c1b21eabd5b5534baaf56d54d1eabc1b5534baaf56c14d1eab8075534baae01d54d2eabc1b5534
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107710833972) c2105tlrl c2105tlrr
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32167909032) c2105tll c2105tlr
noncomputable def c2105trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1575360dadd3bd43836b755750e0dadd3bd4d836b740038eadabd0000d834804ef50003aa555d4000ea94003b6adabd
noncomputable def c2105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000de4cef5000048355d4000120c000006438255d43ab6b74ef536adadd55d4dab6b7400041a4382
noncomputable def c2105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027854752477) c2105trll c2105trlr
noncomputable def c2105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15750eadbc33bd4d836f0d575360dbc33bd43ab6f0cef50e0dbc3000ed835e4cef50003bc355d4000ef0d5750e0dbc3
noncomputable def c2105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24dab615c0090ead85755d4dab615d575360d85755d4dab6f0d575000385755d4383615d5750ead857
noncomputable def c2105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027896695747) c2105trrl c2105trrr
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954259347) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab6b06d403ad5b0836001c1b568ead6c1a38340018000), (unpackWindows 7 3 5 0x1755deab80ef55d477a80038000), c2105t⟩
theorem c2105tlll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlll.values = true := by
  decide +kernel
theorem c2105tllr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tllr.values = true := by
  decide +kernel
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107689862824) c2105tlll c2105tllr (by decide +kernel) c2105tlll_closed c2105tllr_closed
theorem c2105tlrl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlrl.values = true := by
  decide +kernel
theorem c2105tlrr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlrr.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107710833972) c2105tlrl c2105tlrr (by decide +kernel) c2105tlrl_closed c2105tlrr_closed
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32167909032) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trll.values = true := by
  decide +kernel
theorem c2105trlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trlr.values = true := by
  decide +kernel
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027854752477) c2105trll c2105trlr (by decide +kernel) c2105trll_closed c2105trlr_closed
theorem c2105trrl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trrl.values = true := by
  decide +kernel
theorem c2105trrr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trrr.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027896695747) c2105trrl c2105trrr (by decide +kernel) c2105trrl_closed c2105trrr_closed
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954259347) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 9666371297
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040fcc03c04fff0000c330303cfc0f00c
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c30f300f3fc0330fff40c3200cc83f33
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 10946371297
noncomputable def c2107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cc03f3033cc3c333f0cc3cf33f3f03c033f030000c330303cfc3f00c
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c803323fff7fffd3c0c8f0fdfc3f400c13ff33ffccf03f43ffd
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2107tll c2107tlr
noncomputable def c2107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33cfccf0f3fc0cc30f3fc3ccff32ffcc80f323cccbf3320fccbc033
noncomputable def c2107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3fcfcf30f3fc3cf03f3cc0cff033ffff30ffccfff3f003c03cf
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2107t⟩
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tll.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tlr.values = true := by
  decide +kernel
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trl.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107trr.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 12226371297
noncomputable def c2108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0fcfc00ff00ffc3f0f00cfc3f030000c330303c3c0f3f0
noncomputable def c2108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd0cff400c103f07c0fd03f303fcc3c33033cc3cf30ffcc
noncomputable def c2108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c2108tll c2108tlr
noncomputable def c2108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccff330ccccf33303ccc0f32f00ccfffd03ff43ffd00cc8f033
noncomputable def c2108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3cc3cff0f3c0fcf3033fc0cf0cfcc3ff3f003c03cf
noncomputable def c2108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2108trl c2108trr
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2108t⟩
theorem c2108tll_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tll.values = true := by
  decide +kernel
theorem c2108tlr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tlr.values = true := by
  decide +kernel
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c2108tll c2108tlr (by decide +kernel) c2108tll_closed c2108tlr_closed
theorem c2108trl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trl.values = true := by
  decide +kernel
theorem c2108trr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trr.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2108trl c2108trr (by decide +kernel) c2108trl_closed c2108trr_closed
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 14786371297
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x128d5b76a87aa356ddaa22a8d5b76a804a201d5aa1ea880756a88aa201d5aa0077d5b76a8000176d64722a8800050c000156d64722a4800018000000000601ea4800018001de000143007780756a8
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55b76c88aa376dd4d0128ddb753401df76dd4d22a8d5b753404a356dd4d1ea8ddb753401df56dd4d22a8807553404a201d54d0128ddb76a87aa376ddaa22a8ddb76a87aa201d54d1ea8d5b7534
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32176305832) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x936edbc55454dbb6f1651536edbc500243ab6f155150eadbc594543ab6f14ef536edbc5000edbb6af65150003aa5000e3ab6af4ef50003aa50000000c80400036ed2015454000ea94ef50eadbc5
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x251536ed8df3bd4dbb637d51536ed8df54543ab637c00936ed8d73bd43ab637e5150ead8df9454000e35c003b6ed7935454000e35d515000048300017690e08ef50000483000e000de4c0090ead8d7
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98268872) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176deadb80756dda3ab40018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32176305832) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98268872) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 18626371297
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa4da000ee971368003ba53c54000ee967898077c340000000c805b368003ba59b6601df0d00005df7a1c01e201ddea26d48000180000000006022a4800018001e200014301498077c34
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x313c00039df00283bbe77db3c00039df052601ddafe93680039dfa4f0000e77e6d9800068f9e260001a3db36800048300000190e08f150000483c4da000120c0038003893
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955186117) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bbc0018000), (unpackWindows 14 3 5 0x313c52786cf0005278982939b6603c7136d26d6cda78a80038000), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955186117) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 21186371297
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f07c0fd3ff30f3cc03f3000c13c0300ff03ffc0f0f0000c330303cfc0f0cc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03fff00ffc0fff0ffc30f30cfcc0f320fff40332f00cc3ff3
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 25026371297
noncomputable def c2112tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30f0ccfc33033ccfcfc0f00c000c330303cfc3f00c
noncomputable def c2112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffdf03f43ffd3fff7ffcc03f303fcc3ff3000c1
noncomputable def c2112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2112tll c2112tlr
noncomputable def c2112trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcff3f303fcc3ff3fc3cc33f3f00cc30f33c3ccf3f3
noncomputable def c2112trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c2112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c2112trl c2112trr
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2112t⟩
theorem c2112tll_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tll.values = true := by
  decide +kernel
theorem c2112tlr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tlr.values = true := by
  decide +kernel
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2112tll c2112tlr (by decide +kernel) c2112tll_closed c2112tlr_closed
theorem c2112trl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trl.values = true := by
  decide +kernel
theorem c2112trr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trr.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c2112trl c2112trr (by decide +kernel) c2112trl_closed c2112trr_closed
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 728779297
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf150003ca501e201e58a400000032010000cd54804000659aa9d8cae01e5ec232be5f97b0000000006022a4800018001e20001430078e59a954
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf190f2cbeb3c64fcb2facf150000483000e000e24c003b3558930001aa90e080038f2cd463c643cbf374f193f2fcdd00000190e08003bf2cd46
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32453400137) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32cd65f900f2cd55f978f2f7e583cb00018000), (unpackWindows 5 3 5 0x1e3201e278a80038000), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32453400137) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 744779297
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03320fcfbc03300304f3c1000c330303c033c0fd
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 1986387297
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80fdc3f4332f0300c100c0c30c0330c1
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccfffc80330fcb3f23fcb033
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 5826387297
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0fd0ccb33203070c100c0c30f0300fd
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccf00cf033cfc8ff2ffc8cf3
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 8386387297
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ccb0c1fc300c103f430ccc30c0c00c0c30f030f0c
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf303cf0f3f3ccff2ffc83f23ccbf32cfcb033
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 12226387297
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x433538200016cd4e080004ad9aa53bd4000ea940006619aa500000190e08004db30cc80013095b320077800050c00000000601ea4800018000130cc33200000003201
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf986615c003cad985701de01c24dc0038e12b3f3bda000e15c000433091f00016cc247c0004ad24833bd4000120c0006612483000e000de4c000425691f
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078517930) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ad9cc3309587095b30866001c00018000), (unpackWindows 4 3 5 0x1de77a80038000), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078517930) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 14786387297
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0fd0ccb33203070c100c0c30f0300fd
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333ffff20fcb3f23fcb033
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 25026387297
noncomputable def c2120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c0c30f033ccc
noncomputable def c2120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbf320fcb33203f70fd0cc8f32
noncomputable def c2120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2120tll c2120tlr
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffff3cfccff3f3cfff2c0cccf30fcf03f
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2120t⟩
theorem c2120tll_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tll.values = true := by
  decide +kernel
theorem c2120tlr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tlr.values = true := by
  decide +kernel
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2120tll c2120tlr (by decide +kernel) c2120tll_closed c2120tlr_closed
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1986395297
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c103f70fd3333ccc00c0c30f0300c1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3f33fcfff333cfcf33ccbf32c0cc3f3
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 8386395297
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22c631f40008818c7d005ba0631f40004b18c7d00000fceac70f38800c7d0000000006026a4800018001e60001430004818c7d0
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc63f29416eb18fa640000000c804f350003ca505ba063e990004b18fa643ce2000e990004818fa640022063e990008b18fa64
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98433550288) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46800318fc003800399301e601e62ac09a000c63f3cd4000120c00031f94830000c63f31400b318fcf500000190e0a71a000060f
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb31f9eebb768c6318fc003b1f9d4f0000c7e636c09a318c63f026806318fc11a018c63fb76806318fc11a318c63f
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3150895433279) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32616545477) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x63f2c63c0c7b18c031800300018000), (unpackWindows 9 3 5 0x2dd002c03ccf3880113cd400240038000), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98433550288) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3150895433279) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32616545477) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 21186395297
noncomputable def c2123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc0f00c03fc03ff03ffc033f03cfc0f0f0000c33030fc3c3f3f0
noncomputable def c2123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd003040fc1f03f43fcc3ff30f3ccfc33033cc03f33ffcc
noncomputable def c2123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c2123tll c2123tlr
noncomputable def c2123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff30c3cc33f33cfcc033203cc8fffd03ff43ffdffff7c033
noncomputable def c2123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff33fffcfff0fffcc3fff0fffc0fff00fcc0ff00ffc0fff
noncomputable def c2123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2123trl c2123trr
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2123t⟩
theorem c2123tll_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tll.values = true := by
  decide +kernel
theorem c2123tlr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tlr.values = true := by
  decide +kernel
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c2123tll c2123tlr (by decide +kernel) c2123tll_closed c2123tlr_closed
theorem c2123trl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123trl.values = true := by
  decide +kernel
theorem c2123trr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123trr.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2123trl c2123trr (by decide +kernel) c2123trl_closed c2123trr_closed
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 706243337
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3030433230300300033c0c
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 735051357
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x7f0cc33030cc033c0ccc33cf03cc3f30f0c0030c0c0c30ccc000c
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330ccf330c3833200380333f340cd3334cc13c040c13034032
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 767051357
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc33e03ccc0d330400d0ccbf0cf030f0cccc0030c0c033030300c1
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 709467357
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340c100c3c30f0330c1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb00e
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 712667357
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334c0df034ccd00040c100c3c30f0330c1
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c038c3333ccf32c0c8332cccbf32
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 715867357
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340c100c3c30f0330c1
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c038c3333ccf32c0c8332cccbf32
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 719067357
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334c0df0340cdf0300c100c0c30f0c30c1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf00e00ccc333ccbf32c0c8332ccc800e
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 725467357
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0c0004c0c003300cf030f30fcc0c3000c3030f0c3cf0
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc034c0df034cc1f3040c13007c01c30400d
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec038f320ccb332fccb03230cbfcdf334fcd00cbc32
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccff0ec33b30ef03830e3c38c33
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 728667357
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c0c00c3c3000040c1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 731867357
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccd03070c100c3c30f030c0d
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf33ccbf32f0c8332cccb00e
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 735067357
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340c100c3c30f0330c1
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb00e
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 741467357
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334c0df0340cdf0300c100c0c30f0c30c1
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf33ccbf32c0c8332ccc803e
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 744667357
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334c0df034ccd30040c100c3c30f0330c1
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0f8c3333cff320ccb3323cc803e
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 747867357
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccd03070c100c3c30f030c0d
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb03e
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 751067357
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340c100c3c30f0330c1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb03e
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 760667357
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d0f0373cc1033043cc10c03400c10c304f00c000c0f0303cc3330c1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f330cfb3033cc3ccc332300f8c0320c33730cd00cc8033e
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 767067357
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340c100c3c30f0330c1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb03e
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1986275357
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0df0340c100c0c30f0330c1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3f3cff320ccb3323ccb033
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 4546275357
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334c0df0340cdf0300c100c0c30f0c30c1
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cc3333cfcf33ccbf3200c8332cccb033
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 17346275357
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334c0df0340cdf0300c100c0c30f0c30c1
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffc3333cfcf33ccbf3230c8332cccb033
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 22466275357
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0df0340c100c0c30f0330c1
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3f3cff320ccb3323ccb033
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 706291357
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c0c33f0cf3c3ff000c3c30fcc000c
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf333334fcd0304c0d3c34032
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 706299357
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf333334fcd303430d3c34032
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 735107357
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc33200380330304c0d00c0c30f0300cd
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 767107357
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10037ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330ccf3303cc33200f8fcd3c34ccd00c833e
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1986315357
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0cc8cf30304030f030c0d
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 4546315357
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32c0cbccd00c8332f0370c13037c0c00c3c300304ccd
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3fcf3003cc3303cb0f233cf00f
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 8386315357
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0cc8cf30304030f030c0d
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 9666315357
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cf3333ccff300c83323c34ccd3f34c33
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 10946315357
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13037f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf33fcc00f0cc8c333334fcd00c8f33
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 17346315357
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334c320304c0d00c3c30f033c0d
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cc03f33cbcf2f0ccc3f
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 21186315357
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03f0cc8c0d3c34cf30307cccff33c0c00c00f0fc303c1
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 22466315357
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0cc8cf30304030f030c0d
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 715939357
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfdf0040c100c3c30f0330c1
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 747939357
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0fbc330ccbcfdf0c8c3ef0f40c130f7c0c00c3c30f004cfd
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 712747357
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc33f0cbcfd30c8332f0f40c130f7c0c00c3c30c004cfd
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
