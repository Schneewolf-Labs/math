import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4348M : Machine 4 := unpackMachine4 16728711217
noncomputable def c4348tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae71ac6ac40000065382000e0022cb4003c6aeb2d3ae60046ac4000000328100008b38a0573602358b80000000060173600008a05cd958d62e00003ace281
noncomputable def c4348tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae6002196ceb9c6ae65b000e000d65c003a2ce597000eeb3965c075d5d69ba01d608d5d3800055d671e01d60001038000011671e01d6045a6e8075d63574e
noncomputable def c4348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94131074) c4348tl c4348tr
noncomputable def c4348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabac045ab1a82358d620045d6722ce8d5c00200018000), (unpackWindows 4 3 5 0x3ae603ac0038000), c4348t⟩
theorem c4348tl_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tl.values = true := by
  decide +kernel
theorem c4348tr_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348tr.values = true := by
  decide +kernel
theorem c4348t_closed : every (GhostNGram.checkLocal c4348M c4348S 2) c4348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94131074) c4348tl c4348tr (by decide +kernel) c4348tl_closed c4348tr_closed
noncomputable def c4348 : VerifiedNonhalting4 := ⟨c4348M,
  GhostNGram.check_neverHalts c4348M c4348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4348t_closed)⟩
noncomputable def c4349M : Machine 4 := unpackMachine4 17368711217
noncomputable def c4349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae71a468d40000065382000e0022cb4003c68eb2d3ae600468d4000000328100008b38a0573682348b80000000060173680008a05cdb48d22e00003ace281
noncomputable def c4349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae60021b6ceb9c68e6db000e000d65c003a2ce597000eeb3965c075d1d69ba01d608d1d3800051d671e01d60001038000011671e01d6045a6e8075d23474e
noncomputable def c4349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94131074) c4349tl c4349tr
noncomputable def c4349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3ac045a91a02348d220045d6722ce8d1c00200018000), (unpackWindows 4 3 5 0x3ae603ac0038000), c4349t⟩
theorem c4349tl_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349tl.values = true := by
  decide +kernel
theorem c4349tr_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349tr.values = true := by
  decide +kernel
theorem c4349t_closed : every (GhostNGram.checkLocal c4349M c4349S 2) c4349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94131074) c4349tl c4349tr (by decide +kernel) c4349tl_closed c4349tr_closed
noncomputable def c4349 : VerifiedNonhalting4 := ⟨c4349M,
  GhostNGram.check_neverHalts c4349M c4349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4349t_closed)⟩
noncomputable def c4350M : Machine 4 := unpackMachine4 16728719217
noncomputable def c4350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d0c0343c0d3f3c4f0f1033c4fff1f3fc3cf30f0fc3cc30000c3c03003cc000f1
noncomputable def c4350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc3cff3fc0c0c033f00c003f0ff38ff0e0cf38f00e0f0c803f23f038f003
noncomputable def c4350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c4350tl c4350tr
noncomputable def c4350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4350t⟩
theorem c4350tl_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350tl.values = true := by
  decide +kernel
theorem c4350tr_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350tr.values = true := by
  decide +kernel
theorem c4350t_closed : every (GhostNGram.checkLocal c4350M c4350S 2) c4350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c4350tl c4350tr (by decide +kernel) c4350tl_closed c4350tr_closed
noncomputable def c4350 : VerifiedNonhalting4 := ⟨c4350M,
  GhostNGram.check_neverHalts c4350M c4350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4350t_closed)⟩
noncomputable def c4351M : Machine 4 := unpackMachine4 17368719217
noncomputable def c4351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd30cbc323037c0d00c3c3003c4ccd
noncomputable def c4351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3f00fcc3f0fcbc0ef0cfc3f
noncomputable def c4351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4351tl c4351tr
noncomputable def c4351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4351t⟩
theorem c4351tl_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351tl.values = true := by
  decide +kernel
theorem c4351tr_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351tr.values = true := by
  decide +kernel
theorem c4351t_closed : every (GhostNGram.checkLocal c4351M c4351S 1) c4351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4351tl c4351tr (by decide +kernel) c4351tl_closed c4351tr_closed
noncomputable def c4351 : VerifiedNonhalting4 := ⟨c4351M,
  GhostNGram.check_neverHalts c4351M c4351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4351t_closed)⟩
noncomputable def c4352M : Machine 4 := unpackMachine4 16664735237
noncomputable def c4352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303d3c3c4303d003c433ccccf3300f13c03333f0c0030f030000c3c0300cfc0c0cc
noncomputable def c4352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ffccf3830ff3c03b03f230fc833ce33ff40ffdc3ff430fdc3cf4cf3dcc3f403f2
noncomputable def c4352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c4352tl c4352tr
noncomputable def c4352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4352t⟩
theorem c4352tl_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tl.values = true := by
  decide +kernel
theorem c4352tr_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352tr.values = true := by
  decide +kernel
theorem c4352t_closed : every (GhostNGram.checkLocal c4352M c4352S 2) c4352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c4352tl c4352tr (by decide +kernel) c4352tl_closed c4352tr_closed
noncomputable def c4352 : VerifiedNonhalting4 := ⟨c4352M,
  GhostNGram.check_neverHalts c4352M c4352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4352t_closed)⟩
noncomputable def c4353M : Machine 4 := unpackMachine4 16664735337
noncomputable def c4353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33fcc3d33f43f23033c0c00c3c3000300f1
noncomputable def c4353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4353t⟩
theorem c4353t_closed : every (GhostNGram.checkLocal c4353M c4353S 1) c4353t.values = true := by
  decide +kernel
noncomputable def c4353 : VerifiedNonhalting4 := ⟨c4353M,
  GhostNGram.check_neverHalts c4353M c4353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4353t_closed)⟩
noncomputable def c4354M : Machine 4 := unpackMachine4 16664735357
noncomputable def c4354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0380f100c3c30f030c3d
noncomputable def c4354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4354t⟩
theorem c4354t_closed : every (GhostNGram.checkLocal c4354M c4354S 1) c4354t.values = true := by
  decide +kernel
noncomputable def c4354 : VerifiedNonhalting4 := ⟨c4354M,
  GhostNGram.check_neverHalts c4354M c4354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4354t_closed)⟩
noncomputable def c4355M : Machine 4 := unpackMachine4 16664735437
noncomputable def c4355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33fccfdf3f43f203c4c3d00c3c30f0f3c3d
noncomputable def c4355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4355t⟩
theorem c4355t_closed : every (GhostNGram.checkLocal c4355M c4355S 1) c4355t.values = true := by
  decide +kernel
noncomputable def c4355 : VerifiedNonhalting4 := ⟨c4355M,
  GhostNGram.check_neverHalts c4355M c4355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4355t_closed)⟩
noncomputable def c4356M : Machine 4 := unpackMachine4 16664735457
noncomputable def c4356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df0c40f130f7c3c33f0cf000c3c30f3c3cfc
noncomputable def c4356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce33fc3f2f038cce0ff4ffdfcf4cfdf3f7ffd
noncomputable def c4356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4356tl c4356tr
noncomputable def c4356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4356t⟩
theorem c4356tl_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tl.values = true := by
  decide +kernel
theorem c4356tr_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356tr.values = true := by
  decide +kernel
theorem c4356t_closed : every (GhostNGram.checkLocal c4356M c4356S 1) c4356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4356tl c4356tr (by decide +kernel) c4356tl_closed c4356tr_closed
noncomputable def c4356 : VerifiedNonhalting4 := ⟨c4356M,
  GhostNGram.check_neverHalts c4356M c4356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4356t_closed)⟩
noncomputable def c4357M : Machine 4 := unpackMachine4 16664735537
noncomputable def c4357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc3ff000c3c30f3c3c3c
noncomputable def c4357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc0ef33bfce33f4ffd0fc4c3d3cf43f2
noncomputable def c4357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4357tl c4357tr
noncomputable def c4357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4357t⟩
theorem c4357tl_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tl.values = true := by
  decide +kernel
theorem c4357tr_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357tr.values = true := by
  decide +kernel
theorem c4357t_closed : every (GhostNGram.checkLocal c4357M c4357S 1) c4357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4357tl c4357tr (by decide +kernel) c4357tl_closed c4357tr_closed
noncomputable def c4357 : VerifiedNonhalting4 := ⟨c4357M,
  GhostNGram.check_neverHalts c4357M c4357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4357t_closed)⟩
noncomputable def c4358M : Machine 4 := unpackMachine4 16664735557
noncomputable def c4358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0380f100c3c30f0f0c3d
noncomputable def c4358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4358t⟩
theorem c4358t_closed : every (GhostNGram.checkLocal c4358M c4358S 1) c4358t.values = true := by
  decide +kernel
noncomputable def c4358 : VerifiedNonhalting4 := ⟨c4358M,
  GhostNGram.check_neverHalts c4358M c4358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4358t_closed)⟩
noncomputable def c4359M : Machine 4 := unpackMachine4 16664735577
noncomputable def c4359tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc3f0f00cfc030f0000c0f030fc0c0f0f0
noncomputable def c4359tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f030fc3c3f0f03c0ffc0fff0fffc3f03c
noncomputable def c4359tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c4359tlll c4359tllr
noncomputable def c4359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf7f33d03cf4333dfc0f4033d3ccf4303d03cc400f13fff0f3fcfcff03ffcffff0f03d
noncomputable def c4359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c4359tll c4359tlr
noncomputable def c4359trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff7f0fdffcf430fd3c3f403fd
noncomputable def c4359trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038f3f23ffc80cf20fff4fffdffff403f2
noncomputable def c4359trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4359trll c4359trlr
noncomputable def c4359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffc3f3f3ff3bffce0c3fc0fce3cf3bf3ce00f3830ce3c33bf0ce0cf383fce
noncomputable def c4359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c4359trl c4359trr
noncomputable def c4359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c4359tl c4359tr
noncomputable def c4359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4359t⟩
theorem c4359tlll_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tlll.values = true := by
  decide +kernel
theorem c4359tllr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tllr.values = true := by
  decide +kernel
theorem c4359tll_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c4359tlll c4359tllr (by decide +kernel) c4359tlll_closed c4359tllr_closed
theorem c4359tlr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tlr.values = true := by
  decide +kernel
theorem c4359tl_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c4359tll c4359tlr (by decide +kernel) c4359tll_closed c4359tlr_closed
theorem c4359trll_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trll.values = true := by
  decide +kernel
theorem c4359trlr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trlr.values = true := by
  decide +kernel
theorem c4359trl_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4359trll c4359trlr (by decide +kernel) c4359trll_closed c4359trlr_closed
theorem c4359trr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359trr.values = true := by
  decide +kernel
theorem c4359tr_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c4359trl c4359trr (by decide +kernel) c4359trl_closed c4359trr_closed
theorem c4359t_closed : every (GhostNGram.checkLocal c4359M c4359S 2) c4359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c4359tl c4359tr (by decide +kernel) c4359tl_closed c4359tr_closed
noncomputable def c4359 : VerifiedNonhalting4 := ⟨c4359M,
  GhostNGram.check_neverHalts c4359M c4359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4359t_closed)⟩
noncomputable def c4360M : Machine 4 := unpackMachine4 16664735597
noncomputable def c4360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0380f100c3c30f0f0c3d
noncomputable def c4360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4360t⟩
theorem c4360t_closed : every (GhostNGram.checkLocal c4360M c4360S 1) c4360t.values = true := by
  decide +kernel
noncomputable def c4360 : VerifiedNonhalting4 := ⟨c4360M,
  GhostNGram.check_neverHalts c4360M c4360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4360t_closed)⟩
noncomputable def c4361M : Machine 4 := unpackMachine4 16664743217
noncomputable def c4361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f1fcfc4f0f1fc3c433f103cc400f1000c0f031fc0c430f1
noncomputable def c4361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d0fcf4333d3ccf7f33d3c0f7f03d3ffc7fff10c0f4033d
noncomputable def c4361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c4361tll c4361tlr
noncomputable def c4361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce00f3bf00e0c338f0ce3cfc8fff2ffcf40cf200fc8f00e
noncomputable def c4361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffc3f3f0c3fff0ff0ff38ffce3cf3bf3ce03f3bffce
noncomputable def c4361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c4361trl c4361trr
noncomputable def c4361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c4361tl c4361tr
noncomputable def c4361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4361t⟩
theorem c4361tll_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361tll.values = true := by
  decide +kernel
theorem c4361tlr_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361tlr.values = true := by
  decide +kernel
theorem c4361tl_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c4361tll c4361tlr (by decide +kernel) c4361tll_closed c4361tlr_closed
theorem c4361trl_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361trl.values = true := by
  decide +kernel
theorem c4361trr_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361trr.values = true := by
  decide +kernel
theorem c4361tr_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c4361trl c4361trr (by decide +kernel) c4361trl_closed c4361trr_closed
theorem c4361t_closed : every (GhostNGram.checkLocal c4361M c4361S 2) c4361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c4361tl c4361tr (by decide +kernel) c4361tl_closed c4361tr_closed
noncomputable def c4361 : VerifiedNonhalting4 := ⟨c4361M,
  GhostNGram.check_neverHalts c4361M c4361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4361t_closed)⟩
noncomputable def c4362M : Machine 4 := unpackMachine4 16728751217
noncomputable def c4362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3d3c0c83f3dfc0f40f3d3fcf7f0f10c0f400f1000c3c0303c3c4f03d
noncomputable def c4362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff0033cf3bf3ce0c3fcf00efc038f3f200fc833f2fcfc833ce
noncomputable def c4362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c4362tl c4362tr
noncomputable def c4362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4362t⟩
theorem c4362tl_closed : every (GhostNGram.checkLocal c4362M c4362S 2) c4362tl.values = true := by
  decide +kernel
theorem c4362tr_closed : every (GhostNGram.checkLocal c4362M c4362S 2) c4362tr.values = true := by
  decide +kernel
theorem c4362t_closed : every (GhostNGram.checkLocal c4362M c4362S 2) c4362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c4362tl c4362tr (by decide +kernel) c4362tl_closed c4362tr_closed
noncomputable def c4362 : VerifiedNonhalting4 := ⟨c4362M,
  GhostNGram.check_neverHalts c4362M c4362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4362t_closed)⟩
noncomputable def c4363M : Machine 4 := unpackMachine4 17368751217
noncomputable def c4363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccfff0c83f2f03bc3d33f40f100c3c3030f7cfd
noncomputable def c4363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4363t⟩
theorem c4363t_closed : every (GhostNGram.checkLocal c4363M c4363S 1) c4363t.values = true := by
  decide +kernel
noncomputable def c4363 : VerifiedNonhalting4 := ⟨c4363M,
  GhostNGram.check_neverHalts c4363M c4363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4363t_closed)⟩
noncomputable def c4364M : Machine 4 := unpackMachine4 17368759217
noncomputable def c4364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0ef0c83f2f0cfc3d33f40f100c3c3030f7cfd
noncomputable def c4364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4364t⟩
theorem c4364t_closed : every (GhostNGram.checkLocal c4364M c4364S 1) c4364t.values = true := by
  decide +kernel
noncomputable def c4364 : VerifiedNonhalting4 := ⟨c4364M,
  GhostNGram.check_neverHalts c4364M c4364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4364t_closed)⟩
noncomputable def c4365M : Machine 4 := unpackMachine4 16664775237
noncomputable def c4365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0380f100c000c0330c3d
noncomputable def c4365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4365t⟩
theorem c4365t_closed : every (GhostNGram.checkLocal c4365M c4365S 1) c4365t.values = true := by
  decide +kernel
noncomputable def c4365 : VerifiedNonhalting4 := ⟨c4365M,
  GhostNGram.check_neverHalts c4365M c4365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4365t_closed)⟩
noncomputable def c4366M : Machine 4 := unpackMachine4 16664775257
noncomputable def c4366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffffce33fff0e0fcbc0ef33833d00f4c3d03c403003c00cc0fc4f3d
noncomputable def c4366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4366t⟩
theorem c4366t_closed : every (GhostNGram.checkLocal c4366M c4366S 1) c4366t.values = true := by
  decide +kernel
noncomputable def c4366 : VerifiedNonhalting4 := ⟨c4366M,
  GhostNGram.check_neverHalts c4366M c4366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4366t_closed)⟩
noncomputable def c4367M : Machine 4 := unpackMachine4 16664775337
noncomputable def c4367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc0efc380f100c03300330c3d
noncomputable def c4367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4367t⟩
theorem c4367t_closed : every (GhostNGram.checkLocal c4367M c4367S 1) c4367t.values = true := by
  decide +kernel
noncomputable def c4367 : VerifiedNonhalting4 := ⟨c4367M,
  GhostNGram.check_neverHalts c4367M c4367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4367t_closed)⟩
noncomputable def c4368M : Machine 4 := unpackMachine4 16664775437
noncomputable def c4368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c4368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f038cfd03c4c3df0f7cfd
noncomputable def c4368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4368tl c4368tr
noncomputable def c4368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4368t⟩
theorem c4368tl_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tl.values = true := by
  decide +kernel
theorem c4368tr_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368tr.values = true := by
  decide +kernel
theorem c4368t_closed : every (GhostNGram.checkLocal c4368M c4368S 1) c4368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4368tl c4368tr (by decide +kernel) c4368tl_closed c4368tr_closed
noncomputable def c4368 : VerifiedNonhalting4 := ⟨c4368M,
  GhostNGram.check_neverHalts c4368M c4368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4368t_closed)⟩
noncomputable def c4369M : Machine 4 := unpackMachine4 16664775457
noncomputable def c4369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc0e03c403003f0c3d
noncomputable def c4369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4369t⟩
theorem c4369t_closed : every (GhostNGram.checkLocal c4369M c4369S 1) c4369t.values = true := by
  decide +kernel
noncomputable def c4369 : VerifiedNonhalting4 := ⟨c4369M,
  GhostNGram.check_neverHalts c4369M c4369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4369t_closed)⟩
noncomputable def c4370M : Machine 4 := unpackMachine4 16664775477
noncomputable def c4370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d30f40f100c00f003f03f1
noncomputable def c4370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fff0e303bc0e3c3bcce
noncomputable def c4370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4370tl c4370tr
noncomputable def c4370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4370t⟩
theorem c4370tl_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tl.values = true := by
  decide +kernel
theorem c4370tr_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370tr.values = true := by
  decide +kernel
theorem c4370t_closed : every (GhostNGram.checkLocal c4370M c4370S 1) c4370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4370tl c4370tr (by decide +kernel) c4370tl_closed c4370tr_closed
noncomputable def c4370 : VerifiedNonhalting4 := ⟨c4370M,
  GhostNGram.check_neverHalts c4370M c4370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4370t_closed)⟩
noncomputable def c4371M : Machine 4 := unpackMachine4 16664775537
noncomputable def c4371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff33bc0efc3bfce3cf43f130f40fc00c03f003c43f2
noncomputable def c4371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4371t⟩
theorem c4371t_closed : every (GhostNGram.checkLocal c4371M c4371S 1) c4371t.values = true := by
  decide +kernel
noncomputable def c4371 : VerifiedNonhalting4 := ⟨c4371M,
  GhostNGram.check_neverHalts c4371M c4371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4371t_closed)⟩
noncomputable def c4372M : Machine 4 := unpackMachine4 16664775557
noncomputable def c4372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffccef03bf0eff38c3d3cf40f100c00fc0fc43f2
noncomputable def c4372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4372t⟩
theorem c4372t_closed : every (GhostNGram.checkLocal c4372M c4372S 1) c4372t.values = true := by
  decide +kernel
noncomputable def c4372 : VerifiedNonhalting4 := ⟨c4372M,
  GhostNGram.check_neverHalts c4372M c4372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4372t_closed)⟩
noncomputable def c4373M : Machine 4 := unpackMachine4 16664775577
noncomputable def c4373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc0e03c403003f0c3d
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4373t⟩
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 1) c4373t.values = true := by
  decide +kernel
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 16664783217
noncomputable def c4374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffccef03bf0eff38f3d03f43f100c00f130f43f2
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4374t⟩
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 1) c4374t.values = true := by
  decide +kernel
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 16728791217
noncomputable def c4375tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9be6abc2ef4ed9c2f0bbd9be63ac2ef4003c2f0bb53b663ac2ef4ed9aaf0bbd000e002aed400042f02819be6000ea84000000328100000000601f3400001800000abc0a066f9800abb5
noncomputable def c4375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b3781579c27cde055e709f3780759c27cde00026a9b3780759c201da055e708000015781e0001785e078076800050e00000194e080005e053827cda0001439b3780009aa
noncomputable def c4375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678384954301) c4375tll c4375tlr
noncomputable def c4375trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db785e139b37de1784e6cdf585e139f37815784e01db585e139f37d61784e7cde01d6139f37de179c26cde01d6138076de179c26cdf585e709f37d6179c26cdf785e709b37815784e
noncomputable def c4375trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed9c2f07df9be70bc1f7ced9aaf07df3b663ac1f7e6f98eb07df9be6abc1f7e6f980036d73b660029f7c003aaf06979be6000100c0038003697000f0bc1a5e6f9800a7df
noncomputable def c4375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145300609102) c4375trl c4375trr
noncomputable def c4375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31899875778) c4375tl c4375tr
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd61702ae01d61782af01d6000280018000), (unpackWindows 7 3 5 0x137cced9be6f6cde03b40038000), c4375t⟩
theorem c4375tll_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375tll.values = true := by
  decide +kernel
theorem c4375tlr_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375tlr.values = true := by
  decide +kernel
theorem c4375tl_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678384954301) c4375tll c4375tlr (by decide +kernel) c4375tll_closed c4375tlr_closed
theorem c4375trl_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375trl.values = true := by
  decide +kernel
theorem c4375trr_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375trr.values = true := by
  decide +kernel
theorem c4375tr_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145300609102) c4375trl c4375trr (by decide +kernel) c4375trl_closed c4375trr_closed
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 2) c4375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31899875778) c4375tl c4375tr (by decide +kernel) c4375tl_closed c4375tr_closed
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 17368791217
noncomputable def c4376tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9be6abc2ef4ed9c2f0bbd9be63ac2ef66f9800abbd3b663ac2ef4ed9aaf0bbd000e002aed400042f02819be6000ea94000000328100000000601f3480001800000abc0a04003c2f0bb5
noncomputable def c4376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b3781579c27cde055e709f3780759c27cde00026a9b3780759c201da055e708000015781e0001785e078076800050e00000194e080005e053827cde0001439b3780009aa
noncomputable def c4376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678384954301) c4376tll c4376tlr
noncomputable def c4376trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db785e139b37de1784e6cdf585e139f37815784e01db585e139f37d61784e7cde01d6139f37de179c26cde01d6138076de179c26cdf585e709f37d6179c26cdf785e709b37815784e
noncomputable def c4376trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed9c2f07df9be70bc1f7ced9aaf07df3b663ac1f7e6f98eb07df9be6abc1f7e6f980037d73b660029f7c003aaf06979be6000120c0038003697000f0bc1a5e6f9800a7df
noncomputable def c4376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145300609102) c4376trl c4376trr
noncomputable def c4376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31899875778) c4376tl c4376tr
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0bd61702ae01d61782af01d6000280018000), (unpackWindows 7 3 5 0x137cced9be6f6cde03b40038000), c4376t⟩
theorem c4376tll_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tll.values = true := by
  decide +kernel
theorem c4376tlr_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tlr.values = true := by
  decide +kernel
theorem c4376tl_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678384954301) c4376tll c4376tlr (by decide +kernel) c4376tll_closed c4376tlr_closed
theorem c4376trl_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376trl.values = true := by
  decide +kernel
theorem c4376trr_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376trr.values = true := by
  decide +kernel
theorem c4376tr_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145300609102) c4376trl c4376trr (by decide +kernel) c4376trl_closed c4376trr_closed
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 2) c4376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31899875778) c4376tl c4376tr (by decide +kernel) c4376tl_closed c4376tr_closed
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 17048799217
noncomputable def c4377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fff0ef038f0e030cc3d0fc80f100c033000f4c0e
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4377t⟩
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  decide +kernel
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 17688799217
noncomputable def c4378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30f4f3d0fc83f100c03f003c403d
noncomputable def c4378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fffce3c3bf0ef3380f3
noncomputable def c4378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4378tl c4378tr
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378tl_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tl.values = true := by
  decide +kernel
theorem c4378tr_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378tr.values = true := by
  decide +kernel
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4378tl c4378tr (by decide +kernel) c4378tl_closed c4378tr_closed
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 16795847217
noncomputable def c4379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff00fc3ff03800e3038c03f3cbc3233c80f100c303100c83f2
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4379t⟩
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  decide +kernel
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 17051847297
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0333fcc0ef03800300c83f200c000c03c400e
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 17051847337
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef038c0300c83f200c000c03c400e
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 17051847397
noncomputable def c4382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0333fcc0ef03800300c83f200c000c03c400e
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4382t⟩
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  decide +kernel
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 17051847537
noncomputable def c4383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200380f100c00f000f03f1
noncomputable def c4383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf0333fffce3c3bf0ef338c03
noncomputable def c4383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4383tl c4383tr
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383tl_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383tl.values = true := by
  decide +kernel
theorem c4383tr_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383tr.values = true := by
  decide +kernel
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4383tl c4383tr (by decide +kernel) c4383tl_closed c4383tr_closed
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 17051847557
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef038c0300c83f200c003c03c400e
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 17051847597
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccff300fc0efc38f0300380320fc803c00c033003c4c0e
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 17115895217
noncomputable def c4386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef038c0300c83f200c00f1003400e
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4386t⟩
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  decide +kernel
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 17115975217
noncomputable def c4387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200383f100c00f003c403d
noncomputable def c4387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf0333fffce3c3bf0ef338c03
noncomputable def c4387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4387tl c4387tr
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4387t⟩
theorem c4387tl_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tl.values = true := by
  decide +kernel
theorem c4387tr_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387tr.values = true := by
  decide +kernel
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4387tl c4387tr (by decide +kernel) c4387tl_closed c4387tr_closed
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 17371863217
noncomputable def c4388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203cb032f33403230cb0f1c03403100c3c3003c4ccd
noncomputable def c4388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f038c3330fc00ec038ff20fcb3f2ffc8c0e
noncomputable def c4388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4388tl c4388tr
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4388t⟩
theorem c4388tl_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tl.values = true := by
  decide +kernel
theorem c4388tr_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388tr.values = true := by
  decide +kernel
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4388tl c4388tr (by decide +kernel) c4388tl_closed c4388tr_closed
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 17371871217
noncomputable def c4389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc33f0ccc0e003b00ef03bc3200c8c323334030f0c00f1f3343f2
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4389t⟩
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  decide +kernel
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 17371879217
noncomputable def c4390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8032c0c8c32c3c4ccd00c3c3003c7ccd
noncomputable def c4390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cf03fc038c0e3fcbff2003bc0e
noncomputable def c4390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4390tl c4390tr
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4390t⟩
theorem c4390tl_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tl.values = true := by
  decide +kernel
theorem c4390tr_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390tr.values = true := by
  decide +kernel
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4390tl c4390tr (by decide +kernel) c4390tl_closed c4390tr_closed
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 17371911217
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20038ccd3f34032f3c3ff000c3c30fcc00f1
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc333ccccfffc3bccef03830e3c3bfce
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 17371919217
noncomputable def c4392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3233cbcf23337ccd00c3c3003c4032
noncomputable def c4392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcffc33303bc0e30cfc3f
noncomputable def c4392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4392tl c4392tr
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4392t⟩
theorem c4392tl_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tl.values = true := by
  decide +kernel
theorem c4392tr_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392tr.values = true := by
  decide +kernel
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4392tl c4392tr (by decide +kernel) c4392tl_closed c4392tr_closed
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 17371943217
noncomputable def c4393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3dffc7c3d33f40f1f0c7f31f3c0030f0c3f30ffc3cf1
noncomputable def c4393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3ccccffff3bcce3f38c33fc3830e3c38c0e0fc800ef038cce
noncomputable def c4393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4393tl c4393tr
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4393t⟩
theorem c4393tl_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tl.values = true := by
  decide +kernel
theorem c4393tr_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393tr.values = true := by
  decide +kernel
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4393tl c4393tr (by decide +kernel) c4393tl_closed c4393tr_closed
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 17371951217
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc00e303bc0e33f403200c3c3003c43f2
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 17371959217
noncomputable def c4395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff03800e3038c33f0cbcfd00c80f100c3c3033f43f2
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4395t⟩
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395t.values = true := by
  decide +kernel
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 17371983217
noncomputable def c4396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c83f133f43fdf3c3ff000c3c30fcc00f1
noncomputable def c4396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffffce30ccf333c3bf0e0038c0ef03bcce
noncomputable def c4396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4396tl c4396tr
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396tl_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tl.values = true := by
  decide +kernel
theorem c4396tr_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396tr.values = true := by
  decide +kernel
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4396tl c4396tr (by decide +kernel) c4396tl_closed c4396tr_closed
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 17371999217
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e3ff40320fcbff003c7f3000c3c30f3c0cfd
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30ccf3333ffcce3f3bf0e0c38f0e333bfce
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 17435847217
noncomputable def c4398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef0380320fc800e03c7cf100c3c31fcc7ff1
noncomputable def c4398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc333ccccfff338fce3c3bf0e333bfce
noncomputable def c4398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4398tl c4398tr
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4398t⟩
theorem c4398tl_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tl.values = true := by
  decide +kernel
theorem c4398tr_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398tr.values = true := by
  decide +kernel
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4398tl c4398tr (by decide +kernel) c4398tl_closed c4398tr_closed
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 17691847337
noncomputable def c4399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333fff0e303bc0e30cc0320fc80cc00c033003c400e
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4399t⟩
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  decide +kernel
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 17691847397
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200380f100c00f003303f1
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cccf3333fffce3c3bf0ef338c33
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 17691847537
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200380f100c03f003f03f1
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fffce3c3bf0ef338c33
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 17691847557
noncomputable def c4402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30383f200383f100c00fc03c4032
noncomputable def c4402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fffce3c3bf0ef338c33
noncomputable def c4402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4402tl c4402tr
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4402t⟩
theorem c4402tl_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tl.values = true := by
  decide +kernel
theorem c4402tr_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402tr.values = true := by
  decide +kernel
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4402tl c4402tr (by decide +kernel) c4402tl_closed c4402tr_closed
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 17691847597
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200380f100c03f003f03f1
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ccc3f333fffce3c3bf0ef338c33
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 1) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 17755895217
noncomputable def c4404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333fff0e303bc0e30cc0320fc80f100c0330033400e
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4404t⟩
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 1) c4404t.values = true := by
  decide +kernel
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 17755975217
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e00c83f200383f100c03f003c40fd
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fffce3c3bf0ef338c33
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 16735047217
noncomputable def c4406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e3fcbff2f3cbc3233c83f2f3c40f133c40f000c30300fc03f1
noncomputable def c4406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fc30330fffce0f38fcef00c33f
noncomputable def c4406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4406tl c4406tr
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4406t⟩
theorem c4406tl_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406tl.values = true := by
  decide +kernel
theorem c4406tr_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406tr.values = true := by
  decide +kernel
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4406tl c4406tr (by decide +kernel) c4406tl_closed c4406tr_closed
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 16799047217
noncomputable def c4407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff03bc0330fccf2f3c80f100c3031f0c83f2
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4407t⟩
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  decide +kernel
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 17055047237
noncomputable def c4408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0c3c33f0cc3c33f000c3030ccc0c0c
noncomputable def c4408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbc32f3c4ff1ffc7f32
noncomputable def c4408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4408tll c4408tlr
noncomputable def c4408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc030c0ff030f38fcef03bf0ef33bfce
noncomputable def c4408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c4408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c4408trl c4408trr
noncomputable def c4408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4408tl c4408tr
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4408t⟩
theorem c4408tll_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tll.values = true := by
  decide +kernel
theorem c4408tlr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tlr.values = true := by
  decide +kernel
theorem c4408tl_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4408tll c4408tlr (by decide +kernel) c4408tll_closed c4408tlr_closed
theorem c4408trl_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408trl.values = true := by
  decide +kernel
theorem c4408trr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408trr.values = true := by
  decide +kernel
theorem c4408tr_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c4408trl c4408trr (by decide +kernel) c4408trl_closed c4408trr_closed
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4408tl c4408tr (by decide +kernel) c4408tl_closed c4408tr_closed
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 17055047337
noncomputable def c4409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff03bc0330fc0f1f0c8c0c00c000cf0303f2
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4409t⟩
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  decide +kernel
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 17055047377
noncomputable def c4410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffc03f03800300fc00ef0c83f203c40303033c0c30c8c0e
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4410t⟩
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  decide +kernel
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 17055047397
noncomputable def c4411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc03ff03bc0330fcc32f0cbc0c00c0c0c03c43f2
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4411t⟩
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  decide +kernel
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 17055047457
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0c8cf2f3cbc3100c0c3cf0f00f1
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfcc3f333bccef00fc3f
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 17055047537
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbcf203c4ffcfff03f1f3f00fc33f0c3c00c03f0f0f03fc
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffc0330ffcceffcbc0eff3bc3f
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 17055047577
noncomputable def c4414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0efc3bcf2fcc8cf20fcbf3c03c7c3c00c0c3c3cf3c32
noncomputable def c4414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcfccfff0fc33f3cfff03f30fc03333bcce0c0cc3f
noncomputable def c4414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4414tl c4414tr
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4414t⟩
theorem c4414tl_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tl.values = true := by
  decide +kernel
theorem c4414tr_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414tr.values = true := by
  decide +kernel
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4414tl c4414tr (by decide +kernel) c4414tl_closed c4414tr_closed
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 17055047597
noncomputable def c4415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff00c03ff0fcc0ef0c83f203c403030f3c3c30cbc0e
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4415t⟩
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  decide +kernel
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 17375063217
noncomputable def c4416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccffffcbc0e0fcb3f23fcbc33
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4416t⟩
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  decide +kernel
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 17375071217
noncomputable def c4417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0cfc0e30ccc3f0fcbccdf0c80f100c3c30333700e
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4417t⟩
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417t.values = true := by
  decide +kernel
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 17375079217
noncomputable def c4418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f334c32f0cb0f100c3c3003c4ccd
noncomputable def c4418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc333fcbff2f03b03f
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4418t⟩
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  decide +kernel
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 17375103217
noncomputable def c4419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b623c3f134ed8bf0fc4d3f6e000f094003bf14d3501db87e2914000000328100014d50a05b1980787d000000000603b7480001806c6787e1f40000629aa1d
noncomputable def c4419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b623c527aced8bf149eb000e000da5c003d354697000e002badc07e8000baa01db8a6a3480006a85382000e3c535d4000006538201da0001438fdb8000483
noncomputable def c4419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957579357) c4419tl c4419tr
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x314d61f800f14d51f8a0f147e1e3c3c0018000), (unpackWindows 6 3 5 0x7e9fb73b6203b40038000), c4419t⟩
theorem c4419tl_closed : every (GhostNGram.checkLocal c4419M c4419S 2) c4419tl.values = true := by
  decide +kernel
theorem c4419tr_closed : every (GhostNGram.checkLocal c4419M c4419S 2) c4419tr.values = true := by
  decide +kernel
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 2) c4419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957579357) c4419tl c4419tr (by decide +kernel) c4419tl_closed c4419tr_closed
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 17375119217
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ccd00c3c3003c7ccd
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3ff03bc3330fc33f
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 17375143217
noncomputable def c4421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbcfdf0c8cf203c7c3d00c3c30f0c4cfd
noncomputable def c4421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3ff0ccc3ff038ccef33bc3f
noncomputable def c4421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4421tl c4421tr
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4421t⟩
theorem c4421tl_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tl.values = true := by
  decide +kernel
theorem c4421tr_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421tr.values = true := by
  decide +kernel
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4421tl c4421tr (by decide +kernel) c4421tl_closed c4421tr_closed
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 17375151217
noncomputable def c4422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff03bc3330ffcfdf0c80f100c3c3033f43f2
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4422t⟩
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  decide +kernel
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 17375159217
noncomputable def c4423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff03bc3330ffcfdf0c80f100c3c3033f43f2
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4423t⟩
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  decide +kernel
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 17375183217
noncomputable def c4424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f23ff7ffdf0c8cfdf3f40f100c3c300fc43fd
noncomputable def c4424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0fffcef03bccef0ccf3f
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4424t⟩
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tl.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424tr.values = true := by
  decide +kernel
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 1) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 17375191217
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e3fcbff2f3cbc3233c83f2f3f40f133f4cf000c3c303fc03fd
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fc33330fffce0f38fcef0cc33f
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 17375199217
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3338cf2f3c83f233f7cfd00c3c3003c7c32
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0cfcf3ff0ccc3ff0fff3f
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 17439047217
noncomputable def c4427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bcf20fcbc3200c3c3103c4cf2
noncomputable def c4427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3ff33bc3330fc33f
noncomputable def c4427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4427tl c4427tr
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4427t⟩
theorem c4427tl_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tl.values = true := by
  decide +kernel
theorem c4427tr_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427tr.values = true := by
  decide +kernel
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 1) c4427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4427tl c4427tr (by decide +kernel) c4427tl_closed c4427tr_closed
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 17695047237
noncomputable def c4428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f1f0cbccc00c300c33300f1
noncomputable def c4428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc333fcbff2f038c3f
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4428t⟩
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tl.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428tr.values = true := by
  decide +kernel
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 1) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 17695047277
noncomputable def c4429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0383f2f0cbcf2ffcbccc03c40cc00c00f033303f1
noncomputable def c4429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffc3330fc033f33bfce30cfc3f
noncomputable def c4429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4429tl c4429tr
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4429t⟩
theorem c4429tl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tl.values = true := by
  decide +kernel
theorem c4429tr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tr.values = true := by
  decide +kernel
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4429tl c4429tr (by decide +kernel) c4429tl_closed c4429tr_closed
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 17695047337
noncomputable def c4430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbf32f3c80f13f33fccf0c8ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c4430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3ff3bc0efc3bccef0ccc3f
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4430t⟩
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tl.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430tr.values = true := by
  decide +kernel
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 1) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 17695047377
noncomputable def c4431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fcc03c7ccc00c00f03330fcc
noncomputable def c4431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3bff2f03bcf2f0c8f32fcc83f2
noncomputable def c4431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4431tll c4431tlr
noncomputable def c4431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc033fc3bcceff3bc33
noncomputable def c4431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c4431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c4431trl c4431trr
noncomputable def c4431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4431tl c4431tr
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4431t⟩
theorem c4431tll_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tll.values = true := by
  decide +kernel
theorem c4431tlr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tlr.values = true := by
  decide +kernel
theorem c4431tl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4431tll c4431tlr (by decide +kernel) c4431tll_closed c4431tlr_closed
theorem c4431trl_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431trl.values = true := by
  decide +kernel
theorem c4431trr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431trr.values = true := by
  decide +kernel
theorem c4431tr_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c4431trl c4431trr (by decide +kernel) c4431trl_closed c4431trr_closed
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4431tl c4431tr (by decide +kernel) c4431tl_closed c4431tr_closed
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 17695047397
noncomputable def c4432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3ff0ccc3f0cfc3f233cbcf203c40303333cccf0cbc0e
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4432t⟩
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432t.values = true := by
  decide +kernel
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 17695047537
noncomputable def c4433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c43f1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c4433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0fffcef03bccef0ccf3f
noncomputable def c4433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4433tl c4433tr
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4433t⟩
theorem c4433tl_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433tl.values = true := by
  decide +kernel
theorem c4433tr_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433tr.values = true := by
  decide +kernel
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4433tl c4433tr (by decide +kernel) c4433tl_closed c4433tr_closed
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 17695047577
noncomputable def c4434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfc00c00f033f0ffc
noncomputable def c4434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f0383f2fcc8cf2f3c8ff2
noncomputable def c4434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4434tll c4434tlr
noncomputable def c4434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc330f38fceff38333
noncomputable def c4434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c4434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c4434trl c4434trr
noncomputable def c4434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4434tl c4434tr
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4434t⟩
theorem c4434tll_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tll.values = true := by
  decide +kernel
theorem c4434tlr_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tlr.values = true := by
  decide +kernel
theorem c4434tl_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4434tll c4434tlr (by decide +kernel) c4434tll_closed c4434tlr_closed
theorem c4434trl_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434trl.values = true := by
  decide +kernel
theorem c4434trr_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434trr.values = true := by
  decide +kernel
theorem c4434tr_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c4434trl c4434trr (by decide +kernel) c4434trl_closed c4434trr_closed
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4434tl c4434tr (by decide +kernel) c4434tl_closed c4434tr_closed
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 17695047597
noncomputable def c4435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bcf20fcbc0e03c7c3200c0cfcf3f0cf2
noncomputable def c4435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0cfcf3ff0ccc3ff0fff3f
noncomputable def c4435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4435tl c4435tr
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4435t⟩
theorem c4435tl_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tl.values = true := by
  decide +kernel
theorem c4435tr_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tr.values = true := by
  decide +kernel
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4435tl c4435tr (by decide +kernel) c4435tl_closed c4435tr_closed
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 16677455237
noncomputable def c4436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fcbc3ef3370f1333700c00c3c3003c43f2
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4436t⟩
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  decide +kernel
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 16677455337
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cff3337ccd0fcb00c03c7c3000c0c3000300cd
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 16677455357
noncomputable def c4438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0333f0c030c0c03c30f000c3030f0c03f0
noncomputable def c4438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c31f330fccff33c31
noncomputable def c4438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4438tll c4438tlr
noncomputable def c4438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3337c0dffc400d303430d
noncomputable def c4438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfef0f80fe33f83fe
noncomputable def c4438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4438trl c4438trr
noncomputable def c4438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4438tl c4438tr
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4438t⟩
theorem c4438tll_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tll.values = true := by
  decide +kernel
theorem c4438tlr_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tlr.values = true := by
  decide +kernel
theorem c4438tl_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4438tll c4438tlr (by decide +kernel) c4438tll_closed c4438tlr_closed
theorem c4438trl_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438trl.values = true := by
  decide +kernel
theorem c4438trr_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438trr.values = true := by
  decide +kernel
theorem c4438tr_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4438trl c4438trr (by decide +kernel) c4438trl_closed c4438trr_closed
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 1) c4438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4438tl c4438tr (by decide +kernel) c4438tl_closed c4438tr_closed
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 16677455437
noncomputable def c4439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403c00c0c30f0c303c
noncomputable def c4439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fcff2f3343f2cfcbff2
noncomputable def c4439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4439tl c4439tr
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4439t⟩
theorem c4439tl_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tl.values = true := by
  decide +kernel
theorem c4439tr_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439tr.values = true := by
  decide +kernel
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4439tl c4439tr (by decide +kernel) c4439tl_closed c4439tr_closed
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 16677455457
noncomputable def c4440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c70f130f3c3c00c3c30c0f0c31
noncomputable def c4440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccfef3f8cfff0f80fecfc8ff2ffcb0fe
noncomputable def c4440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4440tl c4440tr
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4440t⟩
theorem c4440tl_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tl.values = true := by
  decide +kernel
theorem c4440tr_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440tr.values = true := by
  decide +kernel
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4440tl c4440tr (by decide +kernel) c4440tl_closed c4440tr_closed
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 16677455537
noncomputable def c4441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcf3f03fcc3f3c3c03f0cfcffc03f03fc0cf000c3c30f3c303c
noncomputable def c4441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f83f2f0fbffe3f37ccd0f343f1fff00f13337fcd
noncomputable def c4441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4441tl c4441tr
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4441t⟩
theorem c4441tl_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tl.values = true := by
  decide +kernel
theorem c4441tr_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tr.values = true := by
  decide +kernel
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4441tl c4441tr (by decide +kernel) c4441tl_closed c4441tr_closed
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 16677455557
noncomputable def c4442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf13ff03fccff3ffc33f00fcc3f303c00c3c30f0f3cfc
noncomputable def c4442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ffbc3ef3f8ffeff343cd3f34ccd3fc7ff1f3343f2
noncomputable def c4442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4442tl c4442tr
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4442t⟩
theorem c4442tl_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tl.values = true := by
  decide +kernel
theorem c4442tr_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tr.values = true := by
  decide +kernel
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4442tl c4442tr (by decide +kernel) c4442tl_closed c4442tr_closed
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 16805463217
noncomputable def c4443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23337ccdf0c80f1c3c403100c3c30c0c700d
noncomputable def c4443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f3fcbff2f3c83f2cfcbc3e
noncomputable def c4443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4443tl c4443tr
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4443t⟩
theorem c4443tl_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tl.values = true := by
  decide +kernel
theorem c4443tr_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443tr.values = true := by
  decide +kernel
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4443tl c4443tr (by decide +kernel) c4443tl_closed c4443tr_closed
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 16869463217
noncomputable def c4444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8ccdf33703203c70f100c3c3000c700d
noncomputable def c4444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffffcbc3e0fcb3f23fc8c03
noncomputable def c4444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4444tl c4444tr
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4444t⟩
theorem c4444tl_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444tl.values = true := by
  decide +kernel
theorem c4444tr_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444tr.values = true := by
  decide +kernel
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4444tl c4444tr (by decide +kernel) c4444tl_closed c4444tr_closed
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 16933463217
noncomputable def c4445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccfff0f8003cfc8ff2ffcb003
noncomputable def c4445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4445tl c4445tr
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4445t⟩
theorem c4445tl_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tl.values = true := by
  decide +kernel
theorem c4445tr_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445tr.values = true := by
  decide +kernel
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4445tl c4445tr (by decide +kernel) c4445tl_closed c4445tr_closed
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 17125463217
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8ccd3037c0df3340f1c3c403100c3c30c0c700d
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fcff2ffc83f233cbcf2cfcbc3e
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
noncomputable def c4447M : Machine 4 := unpackMachine4 17189463217
noncomputable def c4447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccffffc8c3e0fcb3f23fcbc3e
noncomputable def c4447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4447tl c4447tr
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4447t⟩
theorem c4447tl_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tl.values = true := by
  decide +kernel
theorem c4447tr_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tr.values = true := by
  decide +kernel
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4447tl c4447tr (by decide +kernel) c4447tl_closed c4447tr_closed
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 17253463217
noncomputable def c4448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccffffcbc3e0fcb3f23fcbc03
noncomputable def c4448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4448tl c4448tr
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4448t⟩
theorem c4448tl_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448tl.values = true := by
  decide +kernel
theorem c4448tr_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448tr.values = true := by
  decide +kernel
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4448tl c4448tr (by decide +kernel) c4448tl_closed c4448tr_closed
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 17381463217
noncomputable def c4449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4449tl c4449tr
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4449t⟩
theorem c4449tl_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449tl.values = true := by
  decide +kernel
theorem c4449tr_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449tr.values = true := by
  decide +kernel
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4449tl c4449tr (by decide +kernel) c4449tl_closed c4449tr_closed
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 17509463217
noncomputable def c4450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4450tl c4450tr
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4450t⟩
theorem c4450tl_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tl.values = true := by
  decide +kernel
theorem c4450tr_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450tr.values = true := by
  decide +kernel
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4450tl c4450tr (by decide +kernel) c4450tl_closed c4450tr_closed
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 17573463217
noncomputable def c4451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4451tl c4451tr
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4451t⟩
theorem c4451tl_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tl.values = true := by
  decide +kernel
theorem c4451tr_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451tr.values = true := by
  decide +kernel
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4451tl c4451tr (by decide +kernel) c4451tl_closed c4451tr_closed
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 17765463217
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 17893463217
noncomputable def c4453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3203c70f100c3c3000c700d
noncomputable def c4453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffff20fcb3f23fcbc3e
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4453t⟩
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tl.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tr.values = true := by
  decide +kernel
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 16677471217
noncomputable def c4454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0c30f1
noncomputable def c4454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fc03ecfc8ff2ffcb03e
noncomputable def c4454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4454tl c4454tr
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4454t⟩
theorem c4454tl_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tl.values = true := by
  decide +kernel
theorem c4454tr_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tr.values = true := by
  decide +kernel
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4454tl c4454tr (by decide +kernel) c4454tl_closed c4454tr_closed
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 16805479217
noncomputable def c4455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd30cbc3203c70f100c3c30c0c4ccd
noncomputable def c4455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccffffcbc3e0fcb3f23fcbc03
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4455t⟩
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tl.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tr.values = true := by
  decide +kernel
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 16869479217
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f33703230cb0f100c3c3003c4ccd
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc033fcbff2f0fbc03
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 16933479217
noncomputable def c4457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f334c320fcb0f100c3c3003c4ccd
noncomputable def c4457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ff003ffcbc3e000fc03
noncomputable def c4457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4457tl c4457tr
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4457t⟩
theorem c4457tl_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tl.values = true := by
  decide +kernel
theorem c4457tr_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tr.values = true := by
  decide +kernel
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4457tl c4457tr (by decide +kernel) c4457tl_closed c4457tr_closed
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 17189479217
noncomputable def c4458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbccd30cb0f100c3c3003c4ccd
noncomputable def c4458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ffc3e3fcbff230fbc03
noncomputable def c4458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4458tl c4458tr
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4458t⟩
theorem c4458tl_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458tl.values = true := by
  decide +kernel
theorem c4458tr_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458tr.values = true := by
  decide +kernel
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4458tl c4458tr (by decide +kernel) c4458tl_closed c4458tr_closed
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 17253479217
noncomputable def c4459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f334c32f0cb0f100c3c3003c4ccd
noncomputable def c4459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc033fcbff2f0fb03f
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4459t⟩
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tl.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tr.values = true := by
  decide +kernel
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 17381479217
noncomputable def c4460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4460t⟩
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  decide +kernel
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 17509479217
noncomputable def c4461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0f100c3c3003c4ccd
noncomputable def c4461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33ffc3ecfc8ff2ffcbc33
noncomputable def c4461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4461tl c4461tr
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4461t⟩
theorem c4461tl_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tl.values = true := by
  decide +kernel
theorem c4461tr_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461tr.values = true := by
  decide +kernel
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4461tl c4461tr (by decide +kernel) c4461tl_closed c4461tr_closed
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 17573479217
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 17765479217
noncomputable def c4463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4463t⟩
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463t.values = true := by
  decide +kernel
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 17893479217
noncomputable def c4464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03f33ffc3e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4464t⟩
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  decide +kernel
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 16677495237
noncomputable def c4465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c333f0003300c03c30f000c3030f0c03f0
noncomputable def c4465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c43cccf30fccc330ccc3c33f0c0333ccc
noncomputable def c4465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c4465tll c4465tlr
noncomputable def c4465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2cfc4ff133c7cf10fc7ff1
noncomputable def c4465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcff8ffef0fbcfe0ffbffe
noncomputable def c4465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4465trl c4465trr
noncomputable def c4465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4465tl c4465tr
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4465t⟩
theorem c4465tll_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tll.values = true := by
  decide +kernel
theorem c4465tlr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tlr.values = true := by
  decide +kernel
theorem c4465tl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c4465tll c4465tlr (by decide +kernel) c4465tll_closed c4465tlr_closed
theorem c4465trl_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trl.values = true := by
  decide +kernel
theorem c4465trr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465trr.values = true := by
  decide +kernel
theorem c4465tr_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4465trl c4465trr (by decide +kernel) c4465trl_closed c4465trr_closed
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4465tl c4465tr (by decide +kernel) c4465tl_closed c4465tr_closed
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 16677495257
noncomputable def c4466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cff3fcbccd0fcbff2c3c7f0c03c430c00c3c303c30ccd
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4466t⟩
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  decide +kernel
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 16677495337
noncomputable def c4467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c4467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffcfbcfefffbfcd0fcbccd03c4ccd3f37c3e
noncomputable def c4467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4467tl c4467tr
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4467t⟩
theorem c4467tl_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tl.values = true := by
  decide +kernel
theorem c4467tr_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467tr.values = true := by
  decide +kernel
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4467tl c4467tr (by decide +kernel) c4467tl_closed c4467tr_closed
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 16677495357
noncomputable def c4468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000f1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c4468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fcfc3e3ccf8ff3e3ff3403f23c334fccd3cf34f03e
noncomputable def c4468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c4468tl c4468tr
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4468t⟩
theorem c4468tl_closed : every (GhostNGram.checkLocal c4468M c4468S 2) c4468tl.values = true := by
  decide +kernel
theorem c4468tr_closed : every (GhostNGram.checkLocal c4468M c4468S 2) c4468tr.values = true := by
  decide +kernel
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 2) c4468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c4468tl c4468tr (by decide +kernel) c4468tl_closed c4468tr_closed
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 16677495377
noncomputable def c4469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000f1fcfc3fff00cc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c4469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fc0c3e3ccf8ff3e3ff3403f23c3340ccd3cf34f03e
noncomputable def c4469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c4469tl c4469tr
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4469t⟩
theorem c4469tl_closed : every (GhostNGram.checkLocal c4469M c4469S 2) c4469tl.values = true := by
  decide +kernel
theorem c4469tr_closed : every (GhostNGram.checkLocal c4469M c4469S 2) c4469tr.values = true := by
  decide +kernel
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 2) c4469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c4469tl c4469tr (by decide +kernel) c4469tl_closed c4469tr_closed
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 16677495437
noncomputable def c4470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c4470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff8fcdff37ccd03c4ccd0f343f2
noncomputable def c4470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4470tl c4470tr
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4470t⟩
theorem c4470tl_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tl.values = true := by
  decide +kernel
theorem c4470tr_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470tr.values = true := by
  decide +kernel
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4470tl c4470tr (by decide +kernel) c4470tl_closed c4470tr_closed
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 16677495457
noncomputable def c4471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf133f3cfcf0c433c3cf0c3c00c3c30f0f3f3c
noncomputable def c4471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe33ffcfe0ff8ffe0fcbc3ef034ccdf334cfe
noncomputable def c4471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4471tl c4471tr
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4471t⟩
theorem c4471tl_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tl.values = true := by
  decide +kernel
theorem c4471tr_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471tr.values = true := by
  decide +kernel
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4471tl c4471tr (by decide +kernel) c4471tl_closed c4471tr_closed
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 16677495537
noncomputable def c4472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf033c3cf00fcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c4472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3fbc3efcfbffeff37ccd3f343f1fff00f133343f2
noncomputable def c4472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4472tl c4472tr
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4472t⟩
theorem c4472tl_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tl.values = true := by
  decide +kernel
theorem c4472tr_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tr.values = true := by
  decide +kernel
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4472tl c4472tr (by decide +kernel) c4472tl_closed c4472tr_closed
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 16677495557
noncomputable def c4473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffc0cf0f3cfcf3cf0ffc033000c3c30fcc3c3c
noncomputable def c4473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffcfbcfefffbfcd0fcbccd0334ccd3f37c3e
noncomputable def c4473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4473tl c4473tr
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4473t⟩
theorem c4473tl_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tl.values = true := by
  decide +kernel
theorem c4473tr_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473tr.values = true := by
  decide +kernel
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4473tl c4473tr (by decide +kernel) c4473tl_closed c4473tr_closed
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 16677495577
noncomputable def c4474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00fc8f03e033f800f1000c3f0300ccf0f0cd
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4474t⟩
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 2) c4474t.values = true := by
  decide +kernel
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 16805503217
noncomputable def c4475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f758003a25000f894b0b40004a5891d00003a624740758003a250000000ca040004b1228100000000600eb48000180bad200006000005312281
noncomputable def c4475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeb7ca5895dbadf29625756f84b126c95be14c49b256f800036d17dd72c4a4f4075d31293d000e01d30b56fb8074c2d01d72c4a4f5f75d31293d
noncomputable def c4475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1579443104813) c4475tll c4475tlr
noncomputable def c4475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x75ca587ca7dd72961f2aeb7806dbc23adf8936f0aeb7e24dbc201d60001239f75800048ebade3a62574000006538200018914e08eb7806dbc2
noncomputable def c4475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeb78074863bade01d218d6fbd3125b73adf894a18eeb7e252863000f4c4965d6fb80035b77dd63a61f280038003597000f2c4965d6fbcb125b7
noncomputable def c4475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31556470730) c4475trl c4475trr
noncomputable def c4475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011345885533) c4475tl c4475tr
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d31296003a5312962589480018000), (unpackWindows 7 3 5 0xb7deeb79d6f7dd603ac0038000), c4475t⟩
theorem c4475tll_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475tll.values = true := by
  decide +kernel
theorem c4475tlr_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475tlr.values = true := by
  decide +kernel
theorem c4475tl_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1579443104813) c4475tll c4475tlr (by decide +kernel) c4475tll_closed c4475tlr_closed
theorem c4475trl_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475trl.values = true := by
  decide +kernel
theorem c4475trr_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475trr.values = true := by
  decide +kernel
theorem c4475tr_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31556470730) c4475trl c4475trr (by decide +kernel) c4475trl_closed c4475trr_closed
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 2) c4475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011345885533) c4475tl c4475tr (by decide +kernel) c4475tl_closed c4475tr_closed
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 16869503217
noncomputable def c4476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x945a0000e080038076c3d41d00000e09a74000038200016c50a040000ed8a1d00000000600ef580001800000000ca040778003b2d
noncomputable def c4476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da58e328800068f000e000de5c003db147977c64000e368e83800040300018a14e08077800058e01de3b6234a2d38000403
noncomputable def c4476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4476tl c4476tr
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0xf8ca3289df101df28b5a7420e88b4e741c0038000), c4476t⟩
theorem c4476tl_closed : every (GhostNGram.checkLocal c4476M c4476S 2) c4476tl.values = true := by
  decide +kernel
theorem c4476tr_closed : every (GhostNGram.checkLocal c4476M c4476S 2) c4476tr.values = true := by
  decide +kernel
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 2) c4476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4476tl c4476tr (by decide +kernel) c4476tl_closed c4476tr_closed
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 16933503217
noncomputable def c4477tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18a14e080038076c3d949a0000e08000006538200016c50a040000ed8a1d00000000600ef580001800000000ca040778003b2d
noncomputable def c4477tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be201da58c0038003797000f6c51e5df19000395b3a10000100d084000040301de3b6234a4d3800040369d0000100e329000068f
noncomputable def c4477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038414) c4477tl c4477tr
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xed800ed6c500018000), (unpackWindows 11 3 5 0x11949f191df101df29350841d0869d1269c0038000), c4477t⟩
theorem c4477tl_closed : every (GhostNGram.checkLocal c4477M c4477S 2) c4477tl.values = true := by
  decide +kernel
theorem c4477tr_closed : every (GhostNGram.checkLocal c4477M c4477S 2) c4477tr.values = true := by
  decide +kernel
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 2) c4477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038414) c4477tl c4477tr (by decide +kernel) c4477tl_closed c4477tr_closed
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 17125503217
noncomputable def c4478tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31003c7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c4478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3f334f30d0fc34ff0d0f034fc0d0c034f00d03034330d
noncomputable def c4478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c4478tll c4478tlr
noncomputable def c4478trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33e3fcf803f23c0f8fc3e3ccc8ff323ff34f0323f0c800f2
noncomputable def c4478trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3ffffc30c0fc3c3ffc30ffcc3ff00ff303ffc0ff3c3
noncomputable def c4478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c4478trl c4478trr
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4478t⟩
theorem c4478tll_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478tll.values = true := by
  decide +kernel
theorem c4478tlr_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478tlr.values = true := by
  decide +kernel
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c4478tll c4478tlr (by decide +kernel) c4478tll_closed c4478tlr_closed
theorem c4478trl_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478trl.values = true := by
  decide +kernel
theorem c4478trr_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478trr.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c4478trl c4478trr (by decide +kernel) c4478trl_closed c4478trr_closed
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 2) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
