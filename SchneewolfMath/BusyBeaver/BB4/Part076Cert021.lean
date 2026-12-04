import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2214M : Machine 4 := unpackMachine4 25089839467
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc34f30d0f034300d3c034fc0d0f0f3f0c00c0f3fc0000003f000fcc000031
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fc0c3f000fc303f0f0fc00f3033ccf3323c0c8fc32003c803f3
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 20494663467
noncomputable def c2215tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1deb8f631cc401debef631cc401deb8c631cc401debec631cc401deb07631cc4000078c63679401deb00231cc4000000000010001deb00000100000070000279401deb04631cc4
noncomputable def c2215tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1deb8c7b1b4801debec7b1b48000efef631b4801deb003b1b4801deb047b1b4800007ec631b48000ef07631b480000700231b480000004631b48000008c631b48000ef8f631b48
noncomputable def c2215tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026497256264) c2215tllll c2215tlllr
noncomputable def c2215tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd79ef63db683bd79003bdb683bd79ec63db683bd790763db683bd798f63db683bd790023db683bd790463db6801deb8f7b1b4801debef7b1b483bd790001db683bd798c63db68
noncomputable def c2215tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8c636a9d000008c63628101df5000004890000004636a9d3bd798f7bdb683bd79ef7bdb683bd798c7bdb683bd79ec7bdb683bd79077bdb680000000002281
noncomputable def c2215tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052752394050408) c2215tllrl c2215tllrr
noncomputable def c2215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32895280028488) c2215tlll c2215tllr
noncomputable def c2215tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x15ec6314d9000ed076314d900015002314d900015046314d9000158c6314d900007002366bd00007ec6366bd000ef07636aad000ef8f636aad000efef636aad000ed000114d9
noncomputable def c2215tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd6d0023d4d93bd6d0463d4d901df58f7b14d901df5ef7b14d93bd6d0001d4d901df58c7b14d901df5ec7b14d9000edef6314d901df5003b14d901df5047b14d901df5077b14d9
noncomputable def c2215tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1020312884441) c2215tlrll c2215tlrlr
noncomputable def c2215tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd6d8f7bd4d93bd6def7bd4d93bd6d8c7bd4d93bd6dec7bd4d93bd6d077bd4d93bd6def63d4d93bd6d003bd4d93bd6dec63d4d93bd6d0763d4d93bd6d8f63d4d93bd6d047bd4d9
noncomputable def c2215tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7002299360000000045382000008c6c5382000ef0000058a01deb077b66e501deb8f7b66e501deb047b66e501deb8c7b66e501debec7b66e501debef7b66e5
noncomputable def c2215tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32895158413029) c2215tlrrl c2215tlrrr
noncomputable def c2215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052703134569689) c2215tlrl c2215tlrr
noncomputable def c2215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026497194669) c2215tll c2215tlr
noncomputable def c2215trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd7904631d463bd798c631d4601debef7a99363bd7900011d463bd7900231d4601debec7a993601deb077a993601deb003a993601deb047a993601deb8c7a993601deb8f7a9936
noncomputable def c2215trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd79ef7b1d46000ef000099563bd79ec7b1d463bd79077b1d463bd798f7b1d463bd79003b1d463bd79047b1d463bd7907631d463bd798f631d463bd79ef631d463bd798c7b1d46
noncomputable def c2215trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052756284742982) c2215trlll c2215trllr
noncomputable def c2215trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x12002318a700012046318a7000efec6315da01df2000008a7000f2000118a7000efef629956000ef046315da000008c629956000ef07629956000ef8f629956000ef8c6315da
noncomputable def c2215trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1df28f7b18a701df28c7b18a701df2ec7b18a701df2077b18a7000f2ef6318a701df2003b18a700012ec6318a7000f2076318a7000f28f6318a701df2047b18a7
noncomputable def c2215trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 79664715943) c2215trlrl c2215trlrr
noncomputable def c2215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73570646) c2215trll c2215trlr
noncomputable def c2215trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3bd72047bd8a73bd728c7bd8a73bd728f63d8a73bd72ef63d8a73bd72003bd8a73bd728c63d8a73bd72ec63d8a73bd720001d8a73bd720023d8a73bd720463d8a73bd720763d8a7
noncomputable def c2215trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7af3a07631ec77af3a8f631ec77af3a04631ec77af3a8c631ec77af3aec631ec77af3a00000ec77af3a00011ec73bd72077bd8a73bd728f7bd8a73bd72ef7bd8a77af3a00231ec7
noncomputable def c2215trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052726221592743) c2215trrll c2215trrlr
noncomputable def c2215trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7af3a0463dec77af3a8c63dec77af3aef7b1ec77af3a0001dec77af3a0023dec77af3aec7b1ec77af3a077b1ec77af3a003b1ec77af3a047b1ec77af3a8c7b1ec77af3a8f7b1ec7
noncomputable def c2215trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7af3aef7bdec77af3aec7bdec77af3a077bdec77af3a8f7bdec77af3a003bdec77af3a047bdec77af3a0763dec77af3a8f63dec77af3aef63dec77af3a8c7bdec7
noncomputable def c2215trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2162992445906631) c2215trrrl c2215trrrr
noncomputable def c2215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2162992496189127) c2215trrl c2215trrr
noncomputable def c2215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32929237112999) c2215trl c2215trr
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34030655798) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 4 5 0xef7bd8f7bd077bdec7bd8c7bd047bd003bdef63d8f63d0763dec63d8c63d0463d0023d0001d8c636ef7b18f7b1077b1ec7b18c7b1047b1003b1ef6318f63107631ec6318c6310463100231000110000200000), (unpackWindows 5 4 5 0x3bd79000ef01deb0000700000), c2215t⟩
theorem c2215tllll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tllll.values = true := by
  decide +kernel
theorem c2215tlllr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlllr.values = true := by
  decide +kernel
theorem c2215tlll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026497256264) c2215tllll c2215tlllr (by decide +kernel) c2215tllll_closed c2215tlllr_closed
theorem c2215tllrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tllrl.values = true := by
  decide +kernel
theorem c2215tllrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tllrr.values = true := by
  decide +kernel
theorem c2215tllr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052752394050408) c2215tllrl c2215tllrr (by decide +kernel) c2215tllrl_closed c2215tllrr_closed
theorem c2215tll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32895280028488) c2215tlll c2215tllr (by decide +kernel) c2215tlll_closed c2215tllr_closed
theorem c2215tlrll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrll.values = true := by
  decide +kernel
theorem c2215tlrlr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrlr.values = true := by
  decide +kernel
theorem c2215tlrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1020312884441) c2215tlrll c2215tlrlr (by decide +kernel) c2215tlrll_closed c2215tlrlr_closed
theorem c2215tlrrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrrl.values = true := by
  decide +kernel
theorem c2215tlrrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrrr.values = true := by
  decide +kernel
theorem c2215tlrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32895158413029) c2215tlrrl c2215tlrrr (by decide +kernel) c2215tlrrl_closed c2215tlrrr_closed
theorem c2215tlr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052703134569689) c2215tlrl c2215tlrr (by decide +kernel) c2215tlrl_closed c2215tlrr_closed
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026497194669) c2215tll c2215tlr (by decide +kernel) c2215tll_closed c2215tlr_closed
theorem c2215trlll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trlll.values = true := by
  decide +kernel
theorem c2215trllr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trllr.values = true := by
  decide +kernel
theorem c2215trll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052756284742982) c2215trlll c2215trllr (by decide +kernel) c2215trlll_closed c2215trllr_closed
theorem c2215trlrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trlrl.values = true := by
  decide +kernel
theorem c2215trlrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trlrr.values = true := by
  decide +kernel
theorem c2215trlr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 79664715943) c2215trlrl c2215trlrr (by decide +kernel) c2215trlrl_closed c2215trlrr_closed
theorem c2215trl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73570646) c2215trll c2215trlr (by decide +kernel) c2215trll_closed c2215trlr_closed
theorem c2215trrll_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrll.values = true := by
  decide +kernel
theorem c2215trrlr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrlr.values = true := by
  decide +kernel
theorem c2215trrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052726221592743) c2215trrll c2215trrlr (by decide +kernel) c2215trrll_closed c2215trrlr_closed
theorem c2215trrrl_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrrl.values = true := by
  decide +kernel
theorem c2215trrrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrrr.values = true := by
  decide +kernel
theorem c2215trrr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2162992445906631) c2215trrrl c2215trrrr (by decide +kernel) c2215trrrl_closed c2215trrrr_closed
theorem c2215trr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2162992496189127) c2215trrl c2215trrr (by decide +kernel) c2215trrl_closed c2215trrr_closed
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32929237112999) c2215trl c2215trr (by decide +kernel) c2215trl_closed c2215trr_closed
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 3) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34030655798) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 21774663467
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8f03d3c0c83ff13cfc40ff13ffc4f0f1000c7f0310cff00000fc000303c0fff033f1
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3fff00fc3fce3ff38f3ce3c33833ce03f38c0ff
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 2590663467
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7c32c3c7c3103c4c3d00c4cfcf3f0c3c0003c00f0f3031
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ff338c0f0c3fff2f0383f233cbcf23fc8cce
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 3870663467
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3130f7c3df0f00310003c0030f3031
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cccec3c8cf2f3cbcce
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 7710663467
noncomputable def c2219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3cf0f3cc00003c00fc03fc0
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7c31f3f3ffc00c7f31
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2219tll c2219tlr
noncomputable def c2219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e03cbcf2ffc8f32fcf4c32f0cbf32
noncomputable def c2219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce333bcce3f38c0f
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2219t⟩
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tll.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tlr.values = true := by
  decide +kernel
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trl.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219trr.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 16670663467
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7c3c0003c0030f0031
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce03c8cf2f3cbcce
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 20510663467
noncomputable def c2221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c0303cc00003c00fc03fc0
noncomputable def c2221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f31f3c7ff100c7c3133f3cfcfff0331
noncomputable def c2221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2221tll c2221tlr
noncomputable def c2221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2303bc0efcc80f23cf7f3df0cbcf2
noncomputable def c2221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f333bcce3f38c3f
noncomputable def c2221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2221trl c2221trr
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tll_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tll.values = true := by
  decide +kernel
theorem c2221tlr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tlr.values = true := by
  decide +kernel
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2221tll c2221tlr (by decide +kernel) c2221tll_closed c2221tlr_closed
theorem c2221trl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221trl.values = true := by
  decide +kernel
theorem c2221trr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221trr.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2221trl c2221trr (by decide +kernel) c2221trl_closed c2221trr_closed
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 21790663467
noncomputable def c2222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c2222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf1ffc4c3df0c7f313ff3ffc00c40f1
noncomputable def c2222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2222tll c2222tlr
noncomputable def c2222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc80f2f3c83f2f3f7c32fcf40fd33f7f32
noncomputable def c2222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3f3bfcefc38ccef338c3f
noncomputable def c2222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2222trl c2222trr
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222tll_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tll.values = true := by
  decide +kernel
theorem c2222tlr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tlr.values = true := by
  decide +kernel
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2222tll c2222tlr (by decide +kernel) c2222tll_closed c2222tlr_closed
theorem c2222trl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222trl.values = true := by
  decide +kernel
theorem c2222trr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222trr.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2222trl c2222trr (by decide +kernel) c2222trl_closed c2222trr_closed
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 1342663467
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d30cbc3100c703130f7c3c03f003c0003c0030f30fc
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cc3e33f8cf203cb0f2f3cbcfe
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 2622663467
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7c3130f7c3df0f00310003c0030f3031
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3c8cfe03cb0f233cbcfe
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 7742663467
noncomputable def c2225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfc03cc00003c000c03fc0
noncomputable def c2225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7c31f3f3ffc00c7f31
noncomputable def c2225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2225tll c2225tlr
noncomputable def c2225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c8ff2ffc80f2fcf7c32fcc8cf2
noncomputable def c2225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c2225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2225trl c2225trr
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tll_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tll.values = true := by
  decide +kernel
theorem c2225tlr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tlr.values = true := by
  decide +kernel
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2225tll c2225tlr (by decide +kernel) c2225tll_closed c2225tlr_closed
theorem c2225trl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trl.values = true := by
  decide +kernel
theorem c2225trr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225trr.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2225trl c2225trr (by decide +kernel) c2225trl_closed c2225trr_closed
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 14142663467
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031f0c4c3df0f0cfc0003c0030f3cfc
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe03cbc3e33f8cff
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 15422663467
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0c80f2f3f8cfd30f7c3d00c4000f000c3cf0c7cfd
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 16702663467
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f80f233f83fff0f7c3130f4c3c0003c0000c7c32
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 20542663467
noncomputable def c2229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c40310ff0ffcfff3c31
noncomputable def c2229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2229tll c2229tlr
noncomputable def c2229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03cbcf2ffcbc32f0f4f3dfcf7f32
noncomputable def c2229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c2229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2229trl c2229trr
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2229t⟩
theorem c2229tll_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tll.values = true := by
  decide +kernel
theorem c2229tlr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tlr.values = true := by
  decide +kernel
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2229tll c2229tlr (by decide +kernel) c2229tll_closed c2229tlr_closed
theorem c2229trl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229trl.values = true := by
  decide +kernel
theorem c2229trr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229trr.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2229trl c2229trr (by decide +kernel) c2229trl_closed c2229trr_closed
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 21822663467
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d0fc4c3d33f4ffc00c4c3c0003c0033f3c31
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0fffc3e33f80f2fff7c320fcbcfe
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 8257879467
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f03c8c32f0cbc0330f7c3c00c403c0003c0030f3c3d
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 9537879467
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c0f2300c00ff0f403d30f4c3c0003c0000c7c32
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 22337879467
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbcfdf0cbc0303f4c3df0f4c3c0003c0000c4cfd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 789079467
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c0003c0030f033c
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338cf2f0f7c3203cbcf2
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 792279467
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40310003c0030f3c31
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccefcf7c3203cbcce
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 795479467
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x114e08135c339ce904d79ce73a41359750cb100019d5a67407780029a504d7a8673a40000002281000fa832d41f358000281000f0cead0000000001003bd200004000038002794000f9cead00000419699d
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9e73a5db0027a83176c009c33a5db00019cea13807780ba84e00010cea138ef9800058b00279ce74b8009ea19d2e00270ce74b80006a0ca1e00010650e08077800048a3be600174b8003975063e
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108331906) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19cea19d00bace730ce750c9750d41800140010000), (unpackWindows 5 3 5 0x1df3002603bc0038000), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108331906) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 821079467
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0c8c3df0f40f200c4ffcfff0c3c0003c000ff3c31
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 827479467
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c7c3130f4cfc0003c0030f0ffc
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe03c83f2f0fbcfe
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 8897879467
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c0003c0030f033c
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccf2f0f7c3203cbcf2
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 22977879467
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cbffdf0cbc330ff4c3df0f4c3c0003c0000c4ffd
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 78695467
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3c8c0ef03b0f2f0f7c3203c8cf2
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 142695467
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3c8c0ef03b0f2f0f7c3203c8cf2
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 270695467
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef038003c3c8cf2f0f7c3203cbcf2
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 398695467
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc7cfc00c40fc3cf3f3c33f0c3c0303cc03c000003003c00fc03c3c
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f3033c38c0ef03bf0e03cbc32fcc8f3d30f7c3dfcf7cf2
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 526695467
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0ef0cbc3d30c80f200c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 718695467
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03c0c0f3303c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f00031cf3f3ccfc0f3f0fcfc033f0f0fcfc3f030fccccf3f33ccc3f0ccfc
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2fc0c800f2fccf7333d3ccf4f032f0cf4033d30cf4f03d300f7c03dfc0f4333d
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3303cff30ef00cfc0f3ccc3bf00e0cc3bfcf2033c8fcf23c038f30e
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 846695467
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2303bc0e03cb0f2f0f4c32f0c8cf2
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 910695467
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0ec0ccc3333cbcf2f0c80f2c3c8c0e
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1166695467
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2f0f7c3203cbcf2
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2590695467
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cfc00c7031f0f00fc0003c0030f0cfc
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff03800f303fcf2f0c80f233c8c0e
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 3870695467
noncomputable def c2251tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c0c0f3f03c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c2251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f4033df00f40331300f4f03dff3f03cfc3f3f3f0fc0c3f0f0fc033f00031
noncomputable def c2251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2251tll c2251tlr
noncomputable def c2251trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f2f0cc8033230cc800f23c0c8c032f00c8f33df0cf4333dfccf7f032
noncomputable def c2251trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0303cf00ffc03c3c0ffcc38330e3cc38f00e3f3cbfcf2fc038300f
noncomputable def c2251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2251trl c2251trr
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c2251t⟩
theorem c2251tll_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tll.values = true := by
  decide +kernel
theorem c2251tlr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tlr.values = true := by
  decide +kernel
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2251tll c2251tlr (by decide +kernel) c2251tll_closed c2251tlr_closed
theorem c2251trl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251trl.values = true := by
  decide +kernel
theorem c2251trr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251trr.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2251trl c2251trr (by decide +kernel) c2251trl_closed c2251trr_closed
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 7710695467
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f0c3c0003c0000f3c3c
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff03800f303c0f2f0f4c32f0c8c0e
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 8990695467
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d00c433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ffc3bc0e3c3800ff3cbf3203cbf3df0f4f3df0c8c0e
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 14110695467
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc7cfc00c40fc3cf3f3c33f0c3c0303cc03c000003003c00fc03c3c
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f3c38c0ef03bf0e03cbc32fcc8f3d30f7c3dfcf7cf2
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 16670695467
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cfc00c40fc0003c0030f0cfc
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0e30cbc3203cbc0e
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 20510695467
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffc3bc0e3c3803ff3cbf3203cbf3df0f4f3df0c8c0e
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 21790695467
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf40f130f7c3dfff0031f3f03fc3ff0331
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c383f2ffc8c0efcc80f233f7cfdf0cbcf2
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f333bcce3f38c3f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 174695467
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303133f3cfc00c7c3c0003c0030f00fc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f8cf2f0f7c3203cbcf2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 238695467
noncomputable def c2259tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3300f0c0fc30030c0000033000fc00330c0
noncomputable def c2259tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0333cfccf0303ccf300fcc0ff303f03c
noncomputable def c2259tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c2259tlll c2259tllr
noncomputable def c2259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf4f03dfc0f4c03d000c40331f00f4fcfc0f3f33cfc333f0f0fcfc3f00cfcf33f3fcfc
noncomputable def c2259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c2259tll c2259tlr
noncomputable def c2259trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f8fcf2ff3cbf0f2003c8f0f2033c8f032300cbc0323ccf7c33d0ccf7333dfccf7f032
noncomputable def c2259trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30cf0c3fc00f30c3fc30ff33ecccf8f33ef0cf8f03efc0f8c33e0ccfb3003
noncomputable def c2259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2259trl c2259trr
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2259t⟩
theorem c2259tlll_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tlll.values = true := by
  decide +kernel
theorem c2259tllr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tllr.values = true := by
  decide +kernel
theorem c2259tll_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c2259tlll c2259tllr (by decide +kernel) c2259tlll_closed c2259tllr_closed
theorem c2259tlr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tlr.values = true := by
  decide +kernel
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c2259tll c2259tlr (by decide +kernel) c2259tll_closed c2259tlr_closed
theorem c2259trl_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259trl.values = true := by
  decide +kernel
theorem c2259trr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259trr.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2259trl c2259trr (by decide +kernel) c2259trl_closed c2259trr_closed
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 302695467
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e000f00333cbcf2f0c80f2c3c8c3e
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 430695467
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3ef0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 494695467
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 558695467
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 750695467
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 878695467
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 942695467
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 1070695467
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3303cbc3df0c8c3e00c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 1342695467
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130f7cfcc3f0cfc00c4c3cf0f003c0003c00c0f00fc
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0f80cfc33ccf2f3c80f230cbc32c3c8c3e
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 2622695467
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f00c00003c00fc00cc0
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f433100f7cfcfcf00fc33f0031
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2269tll c2269tlr
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf3e30fbc3efcf80f2f0cbf323cf7c3d0cf733dfcf7cf2
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 7742695467
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3df3f003103f0f3cfcf0cfcf0f3cc030f03000003c00fc0033c
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfbc3e3cf80cff3c80f233cbc323cf7f3dfcc8c3e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 9022695467
noncomputable def c2271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d00c433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfbc3e3cf80cff3cbf3203cbf3d0cf4f3df0c8c3e
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tl.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271tr.values = true := by
  decide +kernel
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 14142695467
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef0f7c3203cbc3e
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 15422695467
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef0c80f2f0f8c3df3f003103f0000f000c3c33f3c3d
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 16702695467
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef0c80f2f0f8c3df3f003103f0000f000c3c33f3c3d
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 20542695467
noncomputable def c2275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c433130f4ffc33f3cfc0ff3ffc
noncomputable def c2275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2275tll c2275tlr
noncomputable def c2275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3e03cbcf2fcf7c32fccbff2
noncomputable def c2275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f8ffefff8cff
noncomputable def c2275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2275trl c2275trr
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tll_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tll.values = true := by
  decide +kernel
theorem c2275tlr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tlr.values = true := by
  decide +kernel
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2275tll c2275tlr (by decide +kernel) c2275tll_closed c2275tlr_closed
theorem c2275trl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trl.values = true := by
  decide +kernel
theorem c2275trr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275trr.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2275trl c2275trr (by decide +kernel) c2275trl_closed c2275trr_closed
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 21822695467
noncomputable def c2276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf43f130f7c3dfff0031f3f03fc3ff0331
noncomputable def c2276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2276tll c2276tlr
noncomputable def c2276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83f2ffc8c3efcc80f23ff7ffdf0cbcf2
noncomputable def c2276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80ff33fbcfe3ff8cff
noncomputable def c2276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2276trl c2276trr
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tll_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tll.values = true := by
  decide +kernel
theorem c2276tlr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tlr.values = true := by
  decide +kernel
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2276tll c2276tlr (by decide +kernel) c2276tll_closed c2276tlr_closed
theorem c2276trl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trl.values = true := by
  decide +kernel
theorem c2276trr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trr.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2276trl c2276trr (by decide +kernel) c2276trl_closed c2276trr_closed
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
