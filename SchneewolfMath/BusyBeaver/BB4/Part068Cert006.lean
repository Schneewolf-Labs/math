import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c648M : Machine 4 := unpackMachine4 9532967467
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33c000f303c03030c00003000cc003c0
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08f31300830230c4331cff0031c0c7331
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33fb33e3cf80fe3f08c3e030b0c2330833e
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c3030f0c3330cfc3
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 22332967467
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf30c00f03300000300003033c0
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc08ff10fc73f13008331ccc7031cff003130c4f31
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe33f8f3e0cfb33e03fb3c23f08cc2030b0c20f08c3e
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3fccc30f0c0c3cff8ffec30f3c3
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 636967467
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c40c3c000c4303133c00c3c000000c00033000003c
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00030300c0f030030800fe0c0083c020fc080cfe
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 8444967467
noncomputable def c651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c00cf0c33cf0cf0c03c00000c000000f3c03c
noncomputable def c651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002000c43031cc0c4f0fc3ccf3f33c0c3f3f0fc
noncomputable def c651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c651tll c651tlr
noncomputable def c651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe3c0fbf03e003f8f0c20030830c2cc30bf0c2
noncomputable def c651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cf3f300fcc33f3ccfcff3f3
noncomputable def c651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c651trl c651trr
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c651t⟩
theorem c651tll_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tll.values = true := by
  decide +kernel
theorem c651tlr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tlr.values = true := by
  decide +kernel
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c651tll c651tlr (by decide +kernel) c651tll_closed c651tlr_closed
theorem c651trl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trl.values = true := by
  decide +kernel
theorem c651trr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651trr.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c651trl c651trr (by decide +kernel) c651trl_closed c651trr_closed
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 828975467
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc3343031cc0c430cd300f3c03c00000c000000f00031
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3303fbc0fecc00800c2003f803f3
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 828983467
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30023c337f0cd0c334c00df003730cd0c0c40031c00c4003c00000c000c00f33031
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3f03fb00fe303fbc0c2c0308c0c2003f803f3
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 828991467
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3002fc337c002fc03730313c03430cdf00c7c03c000c4c000000030000000f03031
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3fc3cf30f33c3cc03f3f03fbc03e003fbf0c200308f0c2300f830f3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 829015467
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cdcc0c430cd000c4f33cfccf030310ccf3c03c00cf0003c00000c000300f3333c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfcfc0fe00fcf33f3003f8f0c2fc30800c20c00b30020c308c0fe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 829023467
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d30c4031c0c4f310cf003cc0f33000003000c30333c
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3c3f8cc203f83f30308c023c08ccdcc34f0df3370c2
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 829031467
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0343c0d0f0c400310c0c43331000f0c0c033300cc0000000c00030c000c3c
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc03f3033f8033e003f800f3000f833020030830020c3343ccd0f0080c3e
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 829111467
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f330080c203f8c3133f403c000300000c4ffd
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8572967467
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4003c030f0003103c00cf0000000c00033000c3c0
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300f3c30fe033f83cfe0fc0800c20fcc430020f00800fe
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 9852967467
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19d14c08067800040a019ec8b27c406780029a1019e28b27c4000004530200000008a04cfe0053be433f9164ef90003000279400000000400cf40000100000d3ce9e500004f3a281
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33f8014597ccfe459165f000029e755c0000a6ba9b0000c9aea6c0003279d57019e29e79a9fcb8a2c8ce7f2ec8b233800345935be002b164f2b800300535be7f2e000a338067b279e6a
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818915502) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13ce993c8a798b26014e2c88051645828b00010000), (unpackWindows 4 3 5 0x33f8033c0030000), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818915502) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 22652967467
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 8636967467
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33002cc0c43002000c4f33cfccf030310ccf3c03c00cf0003c00000c000300f3333c
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cffcfcf33f33cfcc30cf00fccc0fef03fbf0c20c308f0c2003f833f3
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15036967467
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00803130c7c31f0f0cfc000300000f3cfc
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f83f3f0f80fe33f8cff
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 2364967467
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf4726bdd47a18014ef910c62ffcbc465d135ff8c10c60002bc433d029af7500030002794000cba89e51974000010000000000400cf40000100000135d4400cf44d7fe30
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5445302019e00010298cbaffc9a1632e000a684067affc9a100000114c0800000022810000ba88a059740a6bdfc7a19fe4ef92e867f93be465d1c9af7f006780029a1
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197066623972) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18cbcd7f472000029aea6d0c600535de432e000a3390cbaffc8ce4319fe4d77ae8dff93cae000c014d6fae8d8053cae019f35d5029e8d8053cae7a37fe4f2b80037f935be
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d1c9e59bd974727966fba19fe4597ccf40a7966f65d029e59bde86005165fba18014597de86726bfb37a1829afecee860a6bfb3ba19c9afecde867f9165f
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119978651) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703894057994) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26bfaffc9aebfe4c029f26b14d6ba880010000), (unpackWindows 9 3 5 0x3197019e8632e863d0c65d067a00030000), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197066623972) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119978651) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703894057994) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 6204967467
noncomputable def c665tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x84265cf64d4c9909973d9353132265cf64d4c0001973d9353001a65cf64d4c1909973d9353000060000931400018f6424c5064c800000200000000000080087c6000002000000173d9080264c800001f2c
noncomputable def c665tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x842600b893949909802e24e51322600b893941932025cf7d9001a600b893941909802e24e50841c0002e25099070000b894269a65cf64d4c2269973d9353109a65cf64d4c19070000b8941071c0002e250
noncomputable def c665tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 116163245133132) c665tlll c665tllr
noncomputable def c665tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1099000b8a5719a64002e295c4699000b8a5710064002e295c5321000b8a5712264002e295c400003d9085014c87c00025c6669a600b893942269802e24e5109a600b893940000000021404019300009721
noncomputable def c665tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a62e2966424c898b8a5990864c82e2966424c87c00976cf800062e29664299320b8a599080000642146020064c00002029321f000006022107002e295c6641c00b8a571000000085180801935cf6480a
noncomputable def c665tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110071433962865) c665tlrl c665tlrr
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 116161697584020) c665tll c665tlr
noncomputable def c665trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2698d0973e16600640b8a599c8898d0973e1660063425cf8598698d0973e1664263425cf859909a62e2966429a698b8a5990869a62e29664221098b8a5990a64262e29664222698b8a5990800060025cf4e
noncomputable def c665trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1c71400000b0b0000025cf646e69930002c88a2264c000b222909930002c88a41c5000002c2c64c80025cf7e9932000973df909902e2966721a640b8a599c889902e2966729a640b8a599c869930002c88a
noncomputable def c665trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 336520052041330) c665trll c665trlr
noncomputable def c665trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x89a65cf850374269973e140de64265cf850371909973e140dc84265cf850371a69973e140dc00065cf850370069973e140dd09930973d9231a64c25cf648c89930973d9239a64c25cf648d32265cf85037
noncomputable def c665trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4264025cf721e69900973dc870064025cf721c69900973dc872264025cf721d32100025dc6f1932025db41fc841c0000945f19070009770fe641c0025dc3f41c700002517e64c80976d07f
noncomputable def c665trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 679113198686263) c665trrl c665trrr
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1731030407459) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110115145999938) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xb8973d90025c25cf0002cf642000080000), (unpackWindows 29 3 6 0x269a64269889a61a69a64262109864264c89801a64c87d071c99070841c1907269934264c89931a64c01939a64109902264069904c84001909932064c8000180000), c665t⟩
theorem c665tlll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlll.values = true := by
  decide +kernel
theorem c665tllr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tllr.values = true := by
  decide +kernel
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 116163245133132) c665tlll c665tllr (by decide +kernel) c665tlll_closed c665tllr_closed
theorem c665tlrl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlrl.values = true := by
  decide +kernel
theorem c665tlrr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlrr.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110071433962865) c665tlrl c665tlrr (by decide +kernel) c665tlrl_closed c665tlrr_closed
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 116161697584020) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trll.values = true := by
  decide +kernel
theorem c665trlr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trlr.values = true := by
  decide +kernel
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 336520052041330) c665trll c665trlr (by decide +kernel) c665trll_closed c665trlr_closed
theorem c665trrl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trrl.values = true := by
  decide +kernel
theorem c665trrr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trrr.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 679113198686263) c665trrl c665trrr (by decide +kernel) c665trrl_closed c665trrr_closed
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1731030407459) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110115145999938) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 10044967467
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fc03ff0c0fc03cf0cf3c333f0c03c00cf00fc000000c000000f0c33c
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30b3002cfcc430020030b333103cc73031000c430310ccc43f31
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fe033f800fecccfb3f3e303f83fc2cff0833c20f30b3cc2ccf0b303e
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3ccccfccfccc0cf30f3f3ffe00fcf33fecf3f833fe0fff833f3
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 11324967467
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f0cf3c303f0c33c300f0033c03cf0cfc030f000fc033300000030000c0c000f00003c
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf020cc0b33020c0083f31cfcc73002cccc730310ccc4003103ff0cffc0c0c40f31
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fb3f3e003fb303e0ff0b3fc2cccf833c20f30b3cc2cc30b3f020030830c20330b33c2
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf3033c33f3ccfcccccfcfffb33fe0fffb3cfe033f8ccfe0cff803f3
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 12604967467
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc333f0c3fc303f00f3c33cf00cfc00cf0003c300f00cc000000c00003f00c33c
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf30833c20330830c2cc3083cc2cc0080f310c00b3031000c4303100cc400c2
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffeccff83ffecf3f8c0fecc3f833fecfcfb333e0fcfb303e0ff0b3fc20ccf800fe
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333cc0cf0333cc3cf0cfcf3f3300fcc0f330cccf33330fccf33f3
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 15164967467
noncomputable def c669tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccc0f0f03cfc0f00fc000000c000f0000003c
noncomputable def c669tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff033fcccff3f0fc0c3f330fc3c3f0c3fc
noncomputable def c669tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c669tlll c669tllr
noncomputable def c669tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031ffff000310c0c73ffc03ff0cffc0fff0fffc
noncomputable def c669tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0800c203308f002fc0c40f310c00bf002
noncomputable def c669tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c669tlrl c669tlrr
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c669tll c669tlr
noncomputable def c669trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe0c3fb30fe3c3f800fecc0f8f03efc0f8c0fe
noncomputable def c669trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfffeffff83ffeccff8f3fefcffb3ffe
noncomputable def c669trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c669trll c669trlr
noncomputable def c669trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffc3fc03ff30fff30ffccfccc0ff0c3fcf0ff
noncomputable def c669trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffccfff3cffff3ff03ffc3fff
noncomputable def c669trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209919) c669trrl c669trrr
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c669t⟩
theorem c669tlll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlll.values = true := by
  decide +kernel
theorem c669tllr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tllr.values = true := by
  decide +kernel
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c669tlll c669tllr (by decide +kernel) c669tlll_closed c669tllr_closed
theorem c669tlrl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlrl.values = true := by
  decide +kernel
theorem c669tlrr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlrr.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c669tlrl c669tlrr (by decide +kernel) c669tlrl_closed c669tlrr_closed
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trll.values = true := by
  decide +kernel
theorem c669trlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trlr.values = true := by
  decide +kernel
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c669trll c669trlr (by decide +kernel) c669trll_closed c669trlr_closed
theorem c669trrl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trrl.values = true := by
  decide +kernel
theorem c669trrr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trrr.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209919) c669trrl c669trrr (by decide +kernel) c669trrl_closed c669trrr_closed
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 17724967467
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4300233ff000310c0c40f3c303f00fc000000c000000f0c3fc
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfffcfff803f3303fc00fecc3f83fc20330833c2cc0fb33fe
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 19004967467
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff0003130ff0f0fcfc3f00ffc0c3f00f3c303f00fc000000c000000f330fc
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fecc3fbf03ecc0f8f03e003f80cc20cf083002cc0c40f31003083fc2
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff0c3fcf03fccfcf303ffc0fff03300fcf3ffeccff83ffe3c0cc33f3
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff03ffccfffcffff33ff3cffcc3ff3c3fff0ff0cffff3ff
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 22844967467
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc4300203cc400310c0c433f130ff00f3c303f00fc000000c000000f0cffc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff03fcf3ffe00fccc0ffccff800fecc3f83fc20330833c2cc0f80ffe
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 24124967467
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4300233ff000310c0c40f3c303f00fc000000c000000f0c3fc
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfffcfff803f3303fc00fecc3f83fc20330833c2cc0fb33fe
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 25404967467
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0800c2033080f31000c430310c0080ffc303f0c3fc000f00000300000fc003cf0cffc
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff0ffcc33f303fccc0ffcfffb33fe0fffb30fecc0f800fe0cff803f3
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 2428967467
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033ccfe0f08c3e03f8ffe
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 4988967467
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308c310fc4c0203f03fc000300000f0031
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf33f83fe00f8c3e03f8ffe
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 6268967467
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3103c43f103f03fc000300000f0031
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3003c0cf33f8ffe0f08c3e03f8033
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 8828967467
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c310c0c40c3103ff00c3c00ff0003133f00cf0030f00cc0000000c00003c00003c
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf00fcc03cf0cff80cfe0f3f83ffe003f800c203f083c0203fc430020fc0830fe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 10108967467
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114c080002e65302019e000a28400045732810000bcb2264067c6ec8e933f4c8aeb900032f2c7c433f428aeb90003000279400000000400cf40000100000d15cde500000002281
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfd0a3765733f4c8dd95c000322b99b019ec8af3380000a2b99b000d15e58fc00300515be000d76456f9faadd91bae019e0001029faa8051bae019f15e74c80678a2bcce
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106500866) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8af2c8dc51bc573bb22014579646ec645628ac0010000), (unpackWindows 4 3 5 0x33f4033c0030000), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106500866) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 11388967467
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x114c08067c73c8c90000bdf2324000457528133d1c8aefb00000002281019e000a2840032f7c7c433e5c8e78c0009457be30000d15d5e50000000010033d00000400003000279433e428e78c0cf40a2bbec
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x33d1c8e597c003457b63f33d028e597c0000a2ba9b019fc8af758067c57b4720001c8aea6c00367915be7a2f9e472b800300515be019f1cb24880006f91302019e00010280002f6c91a7a2e01472b80678a2bdd6
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48911106) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5ef91cf22bdf239147315d73c88051e45628ac0010000), (unpackWindows 4 3 5 0x19e67a00030000), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48911106) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 12668967467
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc20030803c203fc43031033c4300203ff00cfc00ff0003c00000c000003f00031
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0033c0f3300fcc0ccf0fff83cfe0cff800fe0ccf83f3e0c3f80333
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 15228967467
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300bc310fc40313ff3ffc30c7cfc03f0cfc30f0000c00003cf0f03fc
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcc0fff3fcffe33fbcfef0f80c20f08c3e03fbffe
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 17788967467
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 22908967467
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 24188967467
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 25468967467
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 8892967467
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c40c31030f003fc000c4cf0030f00cc0000000c00003c00003c
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03cf0c3f80cfe0f3f800c203f083c020fcc430020fc0800fe
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 10172967467
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3033c00003000cc0003c
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b3313cc4c02c0c4c310ff33fc00c4331
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8f3e03fb0fecf08fc2c308cc20f08c3e
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f3cff8ffe0fccff3
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 22972967467
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c310fc40fc000300000f03fc
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccfe0f08c3e03f8ffe
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1276967467
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330080c203f8031000300000f0c31
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 70695487
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c310cf333c00c70c000f33000003000030303c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3033b0ce300c0c2c30803dccc4f310cf4cc2
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 7756967487
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03080ce300c031000300000f0c31
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 20556967487
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c310cf333c00c70c000f33000003000030303c
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330ccc203380c2ccc4f31c30b0ce
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 83367487
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4ccc0000f00c3c00c00c30000000c00033000c0c0
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030333830030f00c00c2030c43c310ccc400ce
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 86567487
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c433cccf0031c30003c0003000cc0303c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f0ce300cf03c308cc2ccc4f3103080ce
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 89767487
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc40310cf333cc0c70c000f33000003000030303c
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3033b0ce300c0c2c30b3023cc43023c08cc2
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 92967487
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c310cf333c00c70c000f33000003000030303c
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3300c303cc0ccc203380c2ccc4f31c30b0ce
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 11635367487
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03c33c33003c00fe003080cc20c00c3031303f00031000f000003000003c003cf00f31
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 16755367487
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x644a0998cd6c00019f3d64450000009f3d61819128009f6cf0644a000002000000000000801b5480000020085d2000000800000600009114
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xd85d00009921000000002140400007cf5850129b5400026484a34d0998cd8428d34009385d0d34d0024e17444a3426633610d34d0998cd84
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301871778816372) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa3610026637644a6c00998d58a35d0000936634d7400024d98d85d0000080a000000085180800003d61460229b540000202800060027cf46
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x34d340099763d128d00265d8f28d340099763c019109f3ca5b006440000282ca36100009d4f34d840002753d129b0000957f
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 232413567804278) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1722281926441) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x27c00997cf5827cf000080000), (unpackWindows 12 3 6 0x34d84a36136175129b29b54019134d34a34d44a34644a000180000), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301871778816372) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 232413567804278) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1722281926441) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
