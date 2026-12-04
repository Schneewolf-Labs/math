import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c392M : Machine 4 := unpackMachine4 23067509097
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f4ffc03c4c3d33c0ff000c0c303cc0cfc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcfcef0fff3f0c380ce00c83320fc8cce
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 91988857
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0ce330ff32ccc8f320338c3d03c70f130c4030c030031f0c4332
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 91988877
noncomputable def c394tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b2d6bab8b36cb5aeae007b016bab8b36c05aeae0fbb016bab801ec002eae2cdb000bab800000000602074000018001ec00020b0fbb000bab8
noncomputable def c394tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0407b016eac801ecb5bab2007b396eac801ecb72eae2cdb2dcbab801ece5aeae2cdb396bab83eece5aeae0fbb2dcbab8
noncomputable def c394tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081037208248) c394tlll c394tllr
noncomputable def c394tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb372b5ad756cdc816b5d53ef205ad75407cad6b5d5b372002d754fbc800b5d581f20001636d038003ca101f2002d75407c816b5d5
noncomputable def c394tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe05d736407c816e5d501f2b5b975407cb96e5d501f2b72d756cdcadcb5d501f2e5ad756cdcb96b5d53ef2e5ad754fbcadcb5d5
noncomputable def c394tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081439860181) c394tlrl c394tlrr
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090061) c394tll c394tlr
noncomputable def c394trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e3820000b748e0807db975cd9000eb757364f68000038201f6b5d7364003b975cd901f605d7364003ad75cd93d9ab5d7364f66b975cd9
noncomputable def c394trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe05add9807b2dd26c2000eb74b76ad03800b7660000e5ba4780002dd291e0000002dc58f68016e91e0000b5ba47807b2d6e936
noncomputable def c394trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61154178) c394trll c394trlr
noncomputable def c394trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb40e000100c07db96b766000eb72dd98003ad6e96e01f6b5add98003b96b76601f605add98003ad6b7663d9ab5add98f66b96b766
noncomputable def c394trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb74ad2c003b96eb4b3d9ae5bad2c07db96eb4b000eb5bad2cf66ad6eb4b000e05bad2cf66816eb4b01f605bad2c07dad6eb4b
noncomputable def c394trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939572027) c394trrl c394trrr
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1058308274022) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1058308316377) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e9396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 7 3 5 0x3ec07b1ed03d9b681c0038000), c394t⟩
theorem c394tlll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlll.values = true := by
  decide +kernel
theorem c394tllr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tllr.values = true := by
  decide +kernel
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081037208248) c394tlll c394tllr (by decide +kernel) c394tlll_closed c394tllr_closed
theorem c394tlrl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlrl.values = true := by
  decide +kernel
theorem c394tlrr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlrr.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081439860181) c394tlrl c394tlrr (by decide +kernel) c394tlrl_closed c394tlrr_closed
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090061) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trll.values = true := by
  decide +kernel
theorem c394trlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trlr.values = true := by
  decide +kernel
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61154178) c394trll c394trlr (by decide +kernel) c394trll_closed c394trlr_closed
theorem c394trrl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trrl.values = true := by
  decide +kernel
theorem c394trrr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trrr.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939572027) c394trrl c394trrr (by decide +kernel) c394trrl_closed c394trrr_closed
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1058308274022) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1058308316377) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 91988897
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c33bf320338003ccc8c3d0cc80f100c300cc3c4f32
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 91989077
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ece5bab20fbb396eac801ecb5bab2007b016eac83eec05bab20fbb2d6eac801ece5aeae007b016bab801ecb5aeae007b00008ac00000000602274000018001ec002eae007b2dcbab8
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f2e5b9754fbcb96e5d501f2b5b975407c816e5d53ef205b9754fbcad6e5d501f2e5ad75407c816b5d501f2b5ad756d138003ca1000a000163627c800058d01f2002d75407cadcb5d5
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb74a47807b2dd26460000b5ba478000000b7163da205ba478000396e91e0000b748e08f688000382000005b8e08003add5cd9000eb5d7364003b975cd901f6b7573640003a52382
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xee5bad2c003add2b4b000e05bad2c07dadd2b33000e002ecec003ad6eb4b000ee5ba5b8003adcb76601f6b72dd98003ad6b766b44e002dd98003816b766000ee5add9ad138000403
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000656346) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941055193) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e9396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 6 3 5 0x7d80f63da3689c0038000), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000656346) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941055193) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 91989097
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ece5bab2007b016eac801ecb5bab2007b2dcbab801ece5aeae0fbb396bab83eecb72eae007b2d6bab801ec05aeae0fbb016bab801ec002eae00000000180b450000060007b00008ac3eec002eae0fbb2d6bab8
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f2e5b975407c816e5d501f2b5b975407cadcb5d501f2e5ad754fbcb96b5d53ef2b72d75407cad6b5d501f205ad754fbc816b5d501f2002d754002800058db4720001634f688003ca13ef2002d754fbcad6b5d5
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3da2002dd9807b016e646000eb733768000396e91e0000002dc580002d6e91e0000b74a4780002dd2382000eb757364000016e382000ee5d736407d8175cd9000eb5d736407dad75cd901f6e5d73640003a52382
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xeb74ad2c003ad6eb4b000ee5bad2c003800bb3b01f6b5baccc07db96eb33000e05bad2cf688000403000eb72dd98003ad6e96e000ee5add9807d816b766000eb5add9807dad6b76601f6e5add9807d816eb33
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941012838) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941055193) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e9396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 5 3 5 0xfb01ec7b440038000), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941012838) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941055193) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1435988817
noncomputable def c398tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce60001a94f7c800048dbdf20001234000000328100000000600f770000180bddc0000600002800048d
noncomputable def c398tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3de8a52a6a6939a94a9a9bd26a52a6a4f4980099a901e80001a9673980099a9a4e600266a6739a94a9a9
noncomputable def c398tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2832933586597) c398tllll c398tlllr
noncomputable def c398tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbd2606aa6a673981aa9a9a4e606aa6a4f7a354a9a99ce6d52a6a6939b54a9a9bd26d52a6a6f7a354a9a9
noncomputable def c398tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4e60001ad6f7a000d9a99ce60001ad6f49800d9a9bde806aa6a6739800d9a9a4e600366a4f7a000d9a9
noncomputable def c398tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063543024041) c398tllrl c398tllrr
noncomputable def c398tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262607829417) c398tlll c398tllr
noncomputable def c398tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e804aa706939812a9c13d2604aa706f7b8003cb9bde80001ad407b8003cb93dee000f2e6739812a9c1
noncomputable def c398tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce70842704f49aa109c101e8a842706739aa109c1a4e69542704f49a5509c101e89542706939aa109c1
noncomputable def c398tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695533758913) c398tlrll c398tlrlr
noncomputable def c398tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbde8a52953807a294a54e3de8a529538f49a94a54e9ce6a52953a939a94a54ebd26a5295380002a1081e00000025458000255081e0000a840e08f49c2109c101e90842704000012a38200010840e08000421081e
noncomputable def c398tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833002858945) c398tlrl c398tlrr
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3249545414325) c398tll c398tlr
noncomputable def c398trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4e606a953af7a354a54e9ce606a953807a354a54ea4e6d529538f49b54a54ebd26d529538f7a354a54e
noncomputable def c398trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbd26003553a939800d54e3d26003553af7a01aa54ebd2606a953807a01aa54e3de806a953a739800d54e
noncomputable def c398trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1050523903310) c398trlll c398trllr
noncomputable def c398trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe04aa178f7b800dbd2bdee0036f4af7b81aabd201ee06aaf48f7b81aabd2000e0036f48f7bb54abd2000ed52af4807bb54abd23deea52af4af7a000d54e000ea52af4807ba94abd2bdeea52af4af7bb54abd2
noncomputable def c398trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063541331278) c398trll c398trlr
noncomputable def c398trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eea84217af7ba55085e000ea84217807ba55085e3dee04aa17af7b812a85e000e9542178f7ba55085e
noncomputable def c398trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdee002559807b80095663dee0025598f7bc21085ebdeea842178003c21085e01ef084217af7bc21085e
noncomputable def c398trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063988037726) c398trrll c398trrlr
noncomputable def c398trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf084290c003a550a43000ea84290c07b80007373dee00368aef7b800da2bbdee0001cdcf7b81aaa2bbdeed52a8ac07b81aaa2b01eed52a8ac07ba94aa2b3deea52a8aef7ba94aa2b3deed52a8aef7b81aaa2b
noncomputable def c398trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939563563) c398trrl c398trrr
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153001566) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695550510414) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x21082a104aa000340d5354a529404a80048000), (unpackWindows 12 3 5 0xbdee7bdc07bdef43de803d2f499e93a4e739cc0038000), c398t⟩
theorem c398tllll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tllll.values = true := by
  decide +kernel
theorem c398tlllr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlllr.values = true := by
  decide +kernel
theorem c398tlll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2832933586597) c398tllll c398tlllr (by decide +kernel) c398tllll_closed c398tlllr_closed
theorem c398tllrl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tllrl.values = true := by
  decide +kernel
theorem c398tllrr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tllrr.values = true := by
  decide +kernel
theorem c398tllr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063543024041) c398tllrl c398tllrr (by decide +kernel) c398tllrl_closed c398tllrr_closed
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262607829417) c398tlll c398tllr (by decide +kernel) c398tlll_closed c398tllr_closed
theorem c398tlrll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlrll.values = true := by
  decide +kernel
theorem c398tlrlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlrlr.values = true := by
  decide +kernel
theorem c398tlrl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695533758913) c398tlrll c398tlrlr (by decide +kernel) c398tlrll_closed c398tlrlr_closed
theorem c398tlrr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlrr.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833002858945) c398tlrl c398tlrr (by decide +kernel) c398tlrl_closed c398tlrr_closed
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3249545414325) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trlll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trlll.values = true := by
  decide +kernel
theorem c398trllr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trllr.values = true := by
  decide +kernel
theorem c398trll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1050523903310) c398trlll c398trllr (by decide +kernel) c398trlll_closed c398trllr_closed
theorem c398trlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trlr.values = true := by
  decide +kernel
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063541331278) c398trll c398trlr (by decide +kernel) c398trll_closed c398trlr_closed
theorem c398trrll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trrll.values = true := by
  decide +kernel
theorem c398trrlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trrlr.values = true := by
  decide +kernel
theorem c398trrl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063988037726) c398trrll c398trrlr (by decide +kernel) c398trrll_closed c398trrlr_closed
theorem c398trrr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trrr.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939563563) c398trrl c398trrr (by decide +kernel) c398trrl_closed c398trrr_closed
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153001566) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695550510414) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 219988817
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8c3d00c00f1c3c7032
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f0cefccb00e0338c03
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1563988817
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03f0cefcc80ce330c332cccb0f100c00f130f4f32
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 411988957
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40f1f3c7c3d3cc4c31f0c430c00c000c00c7f31
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330fcce0338cce300c30e3c38c0e0cc800ef03bf0e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1755988817
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3df0f403d30f433d33c73f003c733000c3030c3c0ff1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f330cc033c0cfc3333830e0338332fff403203c8fce
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 14555988817
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c4c3d0cf7cf000c3c30fcc3ff0
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330cfc330fc0ce3ff433203c83ce
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 731988837
noncomputable def c404tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c404tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c404tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c404tlll c404tllr
noncomputable def c404tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c73ccc333ccc0f33fcc
noncomputable def c404tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff10fc73f13fc4c3d
noncomputable def c404tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c404tlrl c404tlrr
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c404tll c404tlr
noncomputable def c404trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c8032f3f4ffdfff7032
noncomputable def c404trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00e3ccbf320038c0e
noncomputable def c404trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c404trll c404trlr
noncomputable def c404trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38ccefc380cec33bcce
noncomputable def c404trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c404trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c404trrl c404trrr
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tlll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlll.values = true := by
  decide +kernel
theorem c404tllr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tllr.values = true := by
  decide +kernel
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c404tlll c404tllr (by decide +kernel) c404tlll_closed c404tllr_closed
theorem c404tlrl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlrl.values = true := by
  decide +kernel
theorem c404tlrr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlrr.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c404tlrl c404tlrr (by decide +kernel) c404tlrl_closed c404tlrr_closed
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trll_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trll.values = true := by
  decide +kernel
theorem c404trlr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trlr.values = true := by
  decide +kernel
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c404trll c404trlr (by decide +kernel) c404trll_closed c404trlr_closed
theorem c404trrl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trrl.values = true := by
  decide +kernel
theorem c404trrr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trrr.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c404trrl c404trrr (by decide +kernel) c404trrl_closed c404trrr_closed
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 731988857
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0ce33cff32ccc8f320338c3d03c70f130c4030f033031f0c4332
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 731988877
noncomputable def c406tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f23dde5b007cf29796ccbf3ca5e5b007cee9796ccbf3ca72f432fc800396ccbf3ba5e5b32fcf2fbbd0cbf34beef432fceefbbd001f200024b0000000018091d200006032fc8000180cbf201eef432fcee9cbd0
noncomputable def c406tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfba5f794f978003de57e5e000f794002800058dcbf34e52fc00000003281cc8e000f6972fcdf74bf0cbf23dd2fc007cdf74bf0cbf34e5e5b007cdf7796ccbf37dde5b007cd39796c01f23dd2fc007cd394bf0
noncomputable def c406tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503770007916) c406tlll c406tllr
noncomputable def c406tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e05800053943827e64000183800001703827e5f4e5f794f99000038200017dd0e09f97df77de57e5e3ddf794f97df77de57e5fca5f795f97ee97de5000fca5f794f97f297de53e5e3ddf794f97d397de5
noncomputable def c406tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32fcf29ca3ecbf3ba728f807cf29ca3ecbf3cbee8fb2fceefba3e01f3cbee8f807cee9ca3ecbf34bee8fb2fc807ba3e01f34bee8f8000729ca1e00014bee8780006e9ca1e01f201ee8f807ceefba3e
noncomputable def c406tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071863282206) c406tlrl c406tlrr
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071576088037) c406tll c406tlr
noncomputable def c406trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e654e51978f995f7465e7e657dd1978f990f7465ecbf34e31f2807c8f747ca7e643dd197b2fcdf6c7cacbf23db1f2807cdf6c7cacbf3ca31f2807cee8c7cacbf3ba31f2807cf28c7ca01f23db1f2807cd38c7ca
noncomputable def c406trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f978f74e66000e3dd3998f978f74e663e65ca71978f996e9c65e7e65ba71979f99729c65e3e65cbed978f996efb65e7e65bbed978f9952fb65e3e6401ed979f99007b65e7e654bed979f9972fb65e
noncomputable def c406trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171462043230) c406trll c406trlr
noncomputable def c406trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e5f4bef2ccf97807bcb37e5e01ef2ccf97d394cb33e5f7dd32cdf97df74cb37e5f4e532ccf978f74cb3cc8e000120df978000cb33e5f4e53998f97df74e667e5f7dd3998003d394e667e5f4e53999f978f74cb3
noncomputable def c406trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f29ccd3000fcbef34c003ee9ccd3000f4bef34c003800bcc33e5e01ef34c003eefbcd33e5fca732ccf97ee9ccb37e5fba732ccf97f2fbcb33e5fbbef2cdf97eefbcb37e5fcbef2cdf97f29ccb3
noncomputable def c406trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171058764979) c406trrl c406trrr
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039617638) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503753840586) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x729cdd39cbef77dd2fb00f74e5efbb8f77e52fba5e9ca5f741ee8002c0018000), (unpackWindows 8 3 5 0xcbf203e4f993f2f3e5f991c0038000), c406t⟩
theorem c406tlll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlll.values = true := by
  decide +kernel
theorem c406tllr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tllr.values = true := by
  decide +kernel
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503770007916) c406tlll c406tllr (by decide +kernel) c406tlll_closed c406tllr_closed
theorem c406tlrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrl.values = true := by
  decide +kernel
theorem c406tlrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrr.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071863282206) c406tlrl c406tlrr (by decide +kernel) c406tlrl_closed c406tlrr_closed
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071576088037) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trll.values = true := by
  decide +kernel
theorem c406trlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trlr.values = true := by
  decide +kernel
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171462043230) c406trll c406trlr (by decide +kernel) c406trll_closed c406trlr_closed
theorem c406trrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrl.values = true := by
  decide +kernel
theorem c406trrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrr.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171058764979) c406trrl c406trrr (by decide +kernel) c406trrl_closed c406trrr_closed
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039617638) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503753840586) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 731988937
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330f4332033bc0c00c000c30300f1
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 731988957
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80ce03c4030f030c3d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 731988977
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333cccc0e3c383323ff403200380ce
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 731989037
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff4f3d03c4c3d33f7cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf3ff383ce3f38c33fc3830e3c38c0e0cc800ef0380ce
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 731989057
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33203380f100c3c3cf0c4c3d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 731989077
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xee50e08000017038200017dd0e08003d1d7de5ccce000f694003b1d7de53e660000e08000000328101f2e63afc007cee8ebf001f2c75e7b0000000018099d2000060007c80009ac01f3475e7b0002800058d
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf477334c003bafbcd3000ec77334f3338000483000ee63b998003ee8ee66000e002f30cf99b98e65e01f34731d3807c8f7474e00014772878f99807ba1e0000ebee87800031dca1e01f2c731d38f99ee8e65e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47126) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28ee31dc75f601ee8ebb1d71ee9ba39cc751cc6398002c0018000), (unpackWindows 5 3 5 0xf93e67999c0038000), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47126) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 731989137
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ce33cc33230f4cfd3ff40ce
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 731989157
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc0ce3ff43320f380f130f7cfc00c3c3cfff0cfd
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 731989177
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33f38c333ccc0ce33383323ff40320c383ce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 859988817
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc0ce303bc0e30cfc320cc8c3d00c00f100c800e
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 2203988817
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12938e080000009516000004a8e08f188003ab18c62000eac40002a4e3828c6a0001234002800048d3c6a0001236316000018000000000600f1600001800000000ca040788003ab1
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78aa529463c62a94a51a318a55294601e2954a518f18a552946000ea94a518f18812a9468c6204aa518003812a9460000a949c780004a5271e01e204aa518003a552946
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39135006) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x231880098ab000e954a2ec00380098ab01e2000189e31880006273c6200262ac07880095563c620025558f18ca52946000f294a518078ca529468c63294a51a3188009556
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf18ca528cb8c63294a32e318aa528cb01e2a94a32cf18aa528cb01e3294a32c078a5528cb3c62954a32cf18812a8cb000f294a2ec078812a8cb8c6204aa32e318a5528cb
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983902395) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411802732870) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x25292a524aa404a80048000), (unpackWindows 5 3 5 0x46313c6203c40038000), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39135006) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983902395) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411802732870) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1051988957
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4ff130f7c3d0cc40f100c00cc0f30cf1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf330c380cefff40320cc8cce
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1051989037
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3d3cf4ffc33f3cfc0ff3ffc
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383323ff7ffd00c800e
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffce03383ce3f38c33
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 92788857
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d33c7f3103c7cf10cc4c31f0c430c00c000c00c4f31
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce030c0ce3c3bf0e3338c0ef038332fcf4032003830e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 92788897
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c00ce0000c00c3003c4303d000c0000c00c300332
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 92788957
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7cf1fcc40f130f4c31f0c430c00c000c00c4f31
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3380c3fc380ce333bc0e0c3800e00c83323038f0e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 92789037
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2003bffd00c8332f3f43fd3cf40fd33f4ffd
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c3fc380cef03830e3c383ce
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 92789057
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7cf103c4cf130f7c313cc433c00c003c30c7f31
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3380c3fc380ce333bc0e0c3800e00c83323038f0e
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1564788817
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c0ce3ff43320f38f3d0fc4c3d0fc00300cc00f003c4cfd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 476788817
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33380c30c380320cc80ce3cf4c3df0f40f100c033133c7f3d
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 732788837
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff130f4f0c03c4cf1c3c33f000c3030ccc0c0c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce03cc30e0338ccefff40323cf7f3df3f4332
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 732789037
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0f38ffd3cf4cfd0cc80f130f0f3cf3c0030f0c3f30ffc0c3d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 732789057
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7cf130f7c3df0c7f3100c0c3c3cf00f1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce03cff0e0338ccef03830e0cc800e3038f0e
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 732789097
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cef9ae6ac133b80008ac4cee01e6ac0004e59a99c00000000602f148000180001205ba670004e99a99c
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x266cd573740998f35cdd02675cd7374002800058d4cef966aac133be99aab00000000ca067788003ca5
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321753877168) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13aae593933b807964600139ae5938000572cd2600019668e08000699a3820000002dc58000334cd26
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x266cd32fac0998f2cbeb02675cb2fac000334748302663cb357a77880004830000b71d20c099800bbbb
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1314498126) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500034) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1a66b2cd6ab9cd7201e59aad7351e6a05b99a6572c1e58002c0018000), (unpackWindows 5 3 5 0x267702673bc40048000), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321753877168) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1314498126) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500034) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 2204788817
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf4cf13fc4c3dc3c33f000c3030ccc00f1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccce3f380f30cc830ef3f7ffd00c80ce
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 15004788817
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc0ce3ff43320f38f3d03c4c3df3c0030f0c3f30ffc0cfd
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 156948817
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xce0c0c03003c4c3d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 221108857
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3d03080ce30c7c3100c000c00c40f1
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 221108897
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303080ce000cc3d00c000c03c4002
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 221108957
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3d03080ce30c7c3100c000c00c40f1
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 221109037
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c03ce00c0c03c20c3f400c200338303d003f000f1000f000300c0c0f0300c0f000fd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 221109057
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f40c2033bc3100c003c30c40f1
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 221109097
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c0cec3383030308c3dc0080f100c003cc3c70c2
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 221268817
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303080ce00f403003c4c3d
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1501588817
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf033830330f403003c40c2
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 7902068817
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3c0cefcf40c23338c3df0f40f100c033133c4f3d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 20702068817
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4ff130f7c3d03c4cf100c00f00cc43f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030cfccce0f38fce03083c2f3f4ffdfff40ce
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 222708857
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0f0cec3c80ce0c0cc3d03c70f130c40303033031f0c40f2
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 222708877
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fd30f40fdc0cbccc03c4c0c00c0c3033330f1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0c0cec33bff2cfc8ff2c038c03
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 222709057
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f203380f100c0c3cf0c4c3d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 222868817
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33830330f403003c40f2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 7903028817
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce0c0c0f200c00f130f4c0e
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20703028817
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23cf4cfd3ff43f100c00f003c4c3d
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f3830300fccce3038f0e03383ce
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1564948817
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c330f403003c40ce
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 2844948817
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c3f0c40f100c003130c4c3d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4125108817
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c00200c00f130f40ce
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 9244948817
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c3f0c40f100c003130c4c3d
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14365268817
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330f40fd00c0c3003c43c2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14365428817
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330f40fd00c0c3003c43c2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14365908817
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f40cf10c0f43f3d0cfc03ff0000c0303003cc000f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0030c0cc3000fc0cce00f080fc2003380303
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14366068817
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f433f10ffc4303d0ffc00f31000c030300cfc000f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cfc3fce00c0c00c303f0800ce03ff4fffd00f0833ce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14366228817
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f40ffd0c0f43c3d003f433f00ffc03c30000c030300fcc000f1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f03cfc00c30330c003f03f0800ce030080f0200f080303
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14367028817
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4303d003f403fd0cfc03ff0000c030300c3c000f1
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c3000fc033f0cf383fce03fc800ce0c3380303
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14367828817
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc0ff20033803030c0f400fd000c03030003c403f2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 16926708817
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00f0c003f03c0c03ce00c0c00c30c03830fd0c0c800f1000c0f0300c0f400ce
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1756948817
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4ff1ffc7cf1fcc40f10fc7c3100c4c310fc003003c30f0cfc0f31
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3ffce0f38fce0c0cccefff40cef3f4f3dfcf4cfd3ff7cce
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 3037908817
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3dfc0f40c3d0c0f4ccf13f3c7303d3c3c400f1303c40c31000c003300ccc40cf1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c330f3f3380cce3333803033033800c20033b333dff0f4333dfccf4f0ce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
