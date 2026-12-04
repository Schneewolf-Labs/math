import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c2818M : Machine 4 := unpackMachine4 16746247217
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff08c3ec00c3c2cf0b0f100c00f1f008fc2
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 16810247217
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30bc02030b0f100c003103c4c02
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3ecf08fc2ff0b003
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 17066399217
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c20c0fbf0fd3c00bf002003c430fd000c0f030fc0c0f0fd
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3fffc3fbc003fc0f830fe3c3f800ff
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 17386263217
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc334c0203c70f100c0c3000c400d
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff3f0bfc2c3083c2cf08c3e
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 17386271217
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0cd300b0f100c0c3003c40cd
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc03ecf08fc2ff08c3e
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 17386279217
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0cd300b0f100c0c3003c40cd
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3ecf08fc2ff0b033
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 17386303217
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303efc30803c23c00bc0cdcc008f0c2003c4f331fccc43331000c33030cccc4c0cd
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00fc00ff300ccfcfeff3fbc0330f3f8ccfef33fbf33ecccf8f33e033fb3cfe
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 17386319217
noncomputable def c2825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c2825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bcc20f0b3c2300bc02cf34fcdff34cc2
noncomputable def c2825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2825tll c2825tlr
noncomputable def c2825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf333f3f8ffe30fbc3e33fbffe
noncomputable def c2825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcf3fc0fc33fccfff3f
noncomputable def c2825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2825trl c2825trr
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2825t⟩
theorem c2825tll_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tll.values = true := by
  decide +kernel
theorem c2825tlr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tlr.values = true := by
  decide +kernel
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2825tll c2825tlr (by decide +kernel) c2825tll_closed c2825tlr_closed
theorem c2825trl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825trl.values = true := by
  decide +kernel
theorem c2825trr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825trr.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2825trl c2825trr (by decide +kernel) c2825trl_closed c2825trr_closed
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 17386343217
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fdc3f7c0203c70f100c0c30f0c4c3d
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303ffc3e3f0bfc230f8cfe
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 17386351217
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffff0b3c23f08c3ef0080fdc3f40f100c0c30c3c43c2
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 17386359217
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcc3e3f0bfc2c0cc3c2c3f7c02c3c403030c00f103f73c2
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 17386383217
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2f0080fdc3f43c23fc43f1cfc40f100c0c30c3c7ff1
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0fffffb033c3fc3fecff8cfe30fbc3ef3f8ffe
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 17386391217
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ffff0b3c23f08c3ef0080fdc3f40f100c0c30c3c43c2
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 17450247217
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff03fbfc230fb0fecf0bc020f080f100c0c31c3c4fc2
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 17706319217
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fccf3f003ffc0330c0fb303e03cfc33c23c00803c20cf3400303c3c000f1ccf3733c2
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 2) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 17706399217
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f083fd3ff7ffd0fc00f100c0cf0f3c03f1
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f303fc3ff3ffbffef0f8cfef3fb033
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 16749447217
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ffbc0330fbcf10f080f100c303033c7c3e
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 16813447217
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc203c70f100c0031c0c4c02
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff30fb003cf08fc2ff0bc03
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 17069447237
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cf1f3c7c0c00c303030300f1
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffffef0f83fe3ffbc03
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 17069447277
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2f3c70020f080f1c3c4c0c00c3030f030cf1
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00c0ffc3fcffefff83fe30fbc3ecff8003
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 17069447337
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00c0f100c000c30303c2
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 17069447377
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c0ff30f8003300c0020f08c0c00c000c03c403e
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 17069447497
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f03c2
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 17069447537
noncomputable def c2841tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ed7e6b9ab434560b572f1ed7dab9ab47b5e005aad22b7dab9ab48adf9ae6ad0068dab9aac01a39ae6ab000066b99980000000060000022b999801a20022ab22b78016ab4
noncomputable def c2841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68a2b95ce01a36ae5738000666530200015ccca04000006530201a200016380030115cc4000d5cd73116f6d735cbc6bda0b572f0d15d735cbc6bdb5cd72f00000003281
noncomputable def c2841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578000800956) c2841tll c2841tlr
noncomputable def c2841trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30003897000d5cce25ded7e6b96d67b5f6ae5b5a2b7e6b96d63456000100e2b7a2b96d67b5e8ae5b5a2b780166d68ade0021b59ed780086d67b5e0059b5a2b7dab96d6
noncomputable def c2841trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5bdb5cd5f9daf6d7357e75bda0b55f9daf682d57e734575cd5f9d6f681157e76bda0455f9daf68000b5b6bda0002c8d6f68000b5b34560455f9cd1582d57e7
noncomputable def c2841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577997830947) c2841trl c2841trr
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28159219150) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ae6d5ca2b9002d5cd416a8115ae6600200018000), (unpackWindows 8 3 5 0x1a2f6be2b7b5ed5bda68ac0030000), c2841t⟩
theorem c2841tll_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tll.values = true := by
  decide +kernel
theorem c2841tlr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tlr.values = true := by
  decide +kernel
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578000800956) c2841tll c2841tlr (by decide +kernel) c2841tll_closed c2841tlr_closed
theorem c2841trl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841trl.values = true := by
  decide +kernel
theorem c2841trr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841trr.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577997830947) c2841trl c2841trr (by decide +kernel) c2841trl_closed c2841trr_closed
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28159219150) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 17069447597
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f03c2
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 17389463217
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3300fcfc2ff083c2030b0c2cf08c3e
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 17389471217
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303fcc3eff0b03e30cf3c2f3343c2c3c4030f0c00f13334fc2
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 17389479217
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff30fb033cf08fc2ff0bc33
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 17389503217
noncomputable def c2846tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33e43d638d7ef90f58e3533d6000f495f26807ac2d019e01eb0b400000032810001ac72e65eb4800018000000000601ab480001807caa000e3a24d58003d25
noncomputable def c2846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c9a0001638067800058efbe401c7554000006530200018e5cc08df7eb1cbc9ffdfac72f27ff78e3abc9019e38eaf24df78e3abc9019fac72f24cf90071d55
noncomputable def c2846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821399101) c2846tll c2846tlr
noncomputable def c2846trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x37de3d625cbff78f5897237de01c65abff7807196a019e3d625c806fe397fbe37ff8e5fefbfffc757fbe01bf1d5fef8dffc757fbe000d8e5fefbfffe397fbe
noncomputable def c2846trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33e401eab8fef9007aae301bfac71f7cdffeb1c7dfffffac71f7cdff8e3a7dffffe38e9f7fef900036c733d6000120c003000379701be38e9f7c0036b1c7df
noncomputable def c2846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2531212133507) c2846trl c2846trr
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 880115646) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ac7071d007a1eb001c40018000), (unpackWindows 13 3 5 0x7fff37fe037fef919f2ffde6fbc067be4d33d726ac0030000), c2846t⟩
theorem c2846tll_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tll.values = true := by
  decide +kernel
theorem c2846tlr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tlr.values = true := by
  decide +kernel
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821399101) c2846tll c2846tlr (by decide +kernel) c2846tll_closed c2846tlr_closed
theorem c2846trl_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846trl.values = true := by
  decide +kernel
theorem c2846trr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846trr.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2531212133507) c2846trl c2846trr (by decide +kernel) c2846trl_closed c2846trr_closed
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 880115646) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 17389519217
noncomputable def c2847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10337cf03fc3c3000c0c3033c3ff0
noncomputable def c2847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08cc2f3083c2ff34c020f373cd3f37c02
noncomputable def c2847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2847tll c2847tlr
noncomputable def c2847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333ccccffefff8cfe30fbc3ef3fb033
noncomputable def c2847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ff3cfff3ff0fc33fccfc0ff
noncomputable def c2847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2847trl c2847trr
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2847t⟩
theorem c2847tll_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tll.values = true := by
  decide +kernel
theorem c2847tlr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tlr.values = true := by
  decide +kernel
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2847tll c2847tlr (by decide +kernel) c2847tll_closed c2847tlr_closed
theorem c2847trl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trl.values = true := by
  decide +kernel
theorem c2847trr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trr.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2847trl c2847trr (by decide +kernel) c2847trl_closed c2847trr_closed
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 17389543217
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc33f0fcc3e33f8fc20f0b3c2ff0bcfe
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 17389551217
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef0fbc3333f7cfd00c3c3003c43c2
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 17389559217
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0ff30fb033cf08fc2ff0bc33
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 17389583217
noncomputable def c2851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c30f0c03f1
noncomputable def c2851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2fff7c020f0b3fd33f7cfd0ff4ffd
noncomputable def c2851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2851tll c2851tlr
noncomputable def c2851trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfeff08c3ef0f83fe
noncomputable def c2851trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2851trl c2851trr
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tll_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tll.values = true := by
  decide +kernel
theorem c2851tlr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tlr.values = true := by
  decide +kernel
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2851tll c2851tlr (by decide +kernel) c2851tll_closed c2851tlr_closed
theorem c2851trl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trl.values = true := by
  decide +kernel
theorem c2851trr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trr.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2851trl c2851trr (by decide +kernel) c2851trl_closed c2851trr_closed
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 17389591217
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ffbc3330fbcfd0f080f100c3c3033f7c3e
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 17453447217
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc203c70f100c0c31f0c7c02
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0fff3fb03303fb0fe33fbc33
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 17709447237
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f08c3ef0cf0f10f08ccc00c300c03c73c2
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 17709447277
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303fcc3e00fb03e30cf3c2c3c43c2333003003330cc03c4fc2
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 17709447337
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f83c3e0ff3000f100f0830cc0f330030c000c00c3003c3033cc
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fcfcf33cfccfff33ccccff330fcf8f0333f0ccf0f3
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 17709447477
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc3ef0cc0f100c0cfcf3f03c2
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 17709447577
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff80fff0f83c230fbcfc00c0cfc03c43fe
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 16691847237
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e033003000300f1
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 16691855257
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033000d
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 16691895257
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033000d
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 16691943257
noncomputable def c2862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff330cc0f333cc3fc3ff000c03f0cfc00cc
noncomputable def c2862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7ff100f4c3d0fc73f1f0c40f1c3c4ff1
noncomputable def c2862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2862tll c2862tlr
noncomputable def c2862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc230f83c2cf08fc2cff4ffd33f7cfd0ff7ffd
noncomputable def c2862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfffffe03ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c2862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2862trl c2862trr
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tll_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tll.values = true := by
  decide +kernel
theorem c2862tlr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tlr.values = true := by
  decide +kernel
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2862tll c2862tlr (by decide +kernel) c2862tll_closed c2862tlr_closed
theorem c2862trl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862trl.values = true := by
  decide +kernel
theorem c2862trr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862trr.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2862trl c2862trr (by decide +kernel) c2862trl_closed c2862trr_closed
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 16691975257
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e0ff43c233f803d03c43f1033003003c03f00f300fd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 16691983257
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c4030033003d
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 16691847277
noncomputable def c2865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe30f80fe0ff83c203c43f1033003003c03f00f3003e
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2865t⟩
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  decide +kernel
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 16755847297
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc230f803f0f0b0f1300b0cc00c00cc03c73c2
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 16819847297
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b0f1300803100c00ccc3300f1
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b003
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 16883847297
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03f03fc0033f08c3ec00c3c20008c0203c403003330ccc3c73c2
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 17139847297
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f10fc43cc00c03f00330c31
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcffe30f80fe33fb003
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 17779847297
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf10fc43cc00c03f003300f1
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcffe30f8cfe0ffb033
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 16691847337
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf80f100c033003303c2
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 16819847357
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc20c30b30c2cc00b00f10c008c0c230cc40331c0cc700cc000c000ccc00c400f1
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff30cfc00ff00cff003f300ff033f0c0fb03c230f0b3cc2333083cc200f08c003
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 2) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 16883847357
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cc2cc3080cc2cc0080002c000830c2003c7033130cc700cc000c000cc00cc700f1
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ffc0cfcc03f00cfcc33f0000cc3c20c0f803c20f30b3cc2c0f08c003
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 16947847357
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3308ccc2cc30b30020c3080cc2003c7033130cc700cc000c000cc00cc700f1
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ffc0cfcc03f00cfcc33fc000c303e0000f03c2cf30803c230f08c003
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 17203847357
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff3000c03c20c0f8c03f0c3083002cc0080331000c000cc003c40cc2
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 17267847357
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330b30020c30800f1000c000cc00cc43002
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f00cff30030c0f8c0030c00c003f
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 2) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 2) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 2) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 17523847357
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f003fcc03300f08303e300ff30020c3080331000c000cc003c40cc2
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 17587847357
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc03f00cfcf033300cf3033fc0cc03c20c3080cc2003c40030003300331cc008303e
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 17843847357
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff300cc03c20c0f8c03fcc30b30020c3080331000c000cc003c40cc2
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 17907847357
noncomputable def c2880tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x137d1140463cc0096dc84000000003140400064df2dc3c0000000000c0000007137d11800018000b70f063cc7135dc64
noncomputable def c2880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x63c00002c3800007d11460200000b7131808f3190000060200001f2dc4c64018f4d7713310063c96dc4cc4000000314602
noncomputable def c2880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 11997977) c2880tll c2880tlr
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x18f300255859c000600b70f4f00019f2dc3d3c63cc0000192f0001937d13c5cf3190002551b18f31c4df64bcc646000009033cc6577135df8f3196dc4d77e0063c000b31c800066dc4df3e0063dc4df2d18f32100025b560063d37cb31c800060000cf17
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27342987070) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1c4df25b7135dc7cb7002dc0096dc4d76dc4d77134df4537cb0002c00090000c0000), (unpackWindows 5 3 6 0xf3190063c63cc000180000), c2880t⟩
theorem c2880tll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tll.values = true := by
  decide +kernel
theorem c2880tlr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlr.values = true := by
  decide +kernel
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 11997977) c2880tll c2880tlr (by decide +kernel) c2880tll_closed c2880tlr_closed
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27342987070) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 16755847377
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fc3c230f800303c400200c000c0330302
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 16883847377
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c43f10c080cc00c00f00fc03cc
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030c3c303fc3fe30f80fe33f8ffe
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 16947847377
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f0203c70f100c00ccc330c02
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc30c03f03ff0033f08c3e000c0c3
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 17075847377
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80c303c430200c033003303c2
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 17203847377
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e030c30200c00cc03c43c2
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 17267847377
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fcf3e000c3030c083c200c00cc03c4c3e
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 17395847377
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10c083cc3f300f13c300cc00c00f03030ccc
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f30fcc0ff3cf8cfe00f8c3e0cf8ffe
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 17523847377
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00cc03c43c2
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 17587847377
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020f08302cc08f0203c70f100c00ccc333c02
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3ccc3fc0ccc333f0bfc230fbc33
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 17715847377
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080f10fc40cc00c03f00f303c2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 17779847377
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cccfe3ff83f30f083f10c083cc00c00cc03c4c3e
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 17843847377
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00cc03c43c2
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 17907847377
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f333f8ffe0fcc3020f083cc00c00cc03c4c3e
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 16755847397
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33f83030fc43cc03c43f000c00f003303c2
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 16819847397
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f830303c403003303c2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 16883847397
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c02030b0c203c70f100c00ccc330002
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf0300fc0ffc00c3033f08c3e000f303
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 17075847397
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0c0c3c200c00cc03c4c3e
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 17139847397
noncomputable def c2898tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33310fcc43031030c43c310333003cc000c003f0003300fcc
noncomputable def c2898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e0ccf803c203f08303e0cc083f0203fc430020f00800c2
noncomputable def c2898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2898tll c2898tlr
noncomputable def c2898trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30303c0cc0033300c03030f3f833fe003f830fe033f83ffe
noncomputable def c2898trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc00ff033fc03ff33f0c003f3030cccc330f0c0c3f
noncomputable def c2898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c2898trl c2898trr
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2898t⟩
theorem c2898tll_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tll.values = true := by
  decide +kernel
theorem c2898tlr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tlr.values = true := by
  decide +kernel
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2898tll c2898tlr (by decide +kernel) c2898tll_closed c2898tlr_closed
theorem c2898trl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898trl.values = true := by
  decide +kernel
theorem c2898trr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898trr.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c2898trl c2898trr (by decide +kernel) c2898trl_closed c2898trr_closed
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 17203847397
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3e000c30300083c200c00cc03c4c3e
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 17459847397
noncomputable def c2900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fc3fe30f8cfe3ff8ff133c43f10f300300fc00cc03c43c2
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2900t⟩
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  decide +kernel
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 17715847397
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8f3e33f83330f080f10fc40cc00c00f00f30c3e
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 17779847397
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0ccc3c200c00cc03c4c3e
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 17843847397
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff00ccc303e300ccc03f0330830c2cc30800f1000c000cccc00803c2
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 16691855437
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f00fcc3f003c00c0c30f0c303c
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f08c3e03fc3c203370cd33373c2
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 16691871437
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fc3fec3f8cfecff8c3e0f0b03e3f34ccdf3343cdff340fe
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 16691895437
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f00fc33f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff3cf83c230f8cfe3f37ccd0f340f13ff3ffc3337fcd
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 16691911437
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80fffcf833e3cf8cfe0f08fcdff34ccd03c43f1f334c3e
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 16691935437
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fccfdf3f43c2f0f00fc00c3c3030f00f1
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 16691943437
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8cfef3fbcfd03c7c3d33f43c2
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 16691951437
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80ff0f08cfdf3f4c3ef3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 16691975437
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c230f8cfdfff00f1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 16691983437
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe3ff7ffd33f7cfd0ff43c2
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 16691991437
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fe3ffbffe0f08c3e0fc4cfdf3f4cfe
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 16691999437
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff30f8cfe33f7cfd0f0bcfe
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 16691855457
noncomputable def c2915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f00fcc3f33f000c30300fc0ff0
noncomputable def c2915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30373f13fc4cf130c40f1c3c43f1
noncomputable def c2915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2915tll c2915tlr
noncomputable def c2915trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8fc230f83c20f373cd3f373c2
noncomputable def c2915trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcffe33f83fecff80ff
noncomputable def c2915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2915trl c2915trr
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2915t⟩
theorem c2915tll_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tll.values = true := by
  decide +kernel
theorem c2915tlr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tlr.values = true := by
  decide +kernel
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2915tll c2915tlr (by decide +kernel) c2915tll_closed c2915tlr_closed
theorem c2915trl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915trl.values = true := by
  decide +kernel
theorem c2915trr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915trr.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2915trl c2915trr (by decide +kernel) c2915trl_closed c2915trr_closed
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 16691895457
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc4c3103c4cf10cf00fc00c03f000f03fc
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ff80ff30f80fe3334fcd0f08cfe
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 16691911457
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343fc00c00f003f00f1
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc33e0f0803e30f8f3e
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 16691935457
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff00fc00c3c30f0f03fc
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef3f83c230f4cfdf3f4c3e
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 16691943457
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccfef3f83c233f7cfd30f8c3df0c40f13ff003003f03fcfff3c3d
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 16691975457
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 16691983457
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 16691991457
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43fc00c03f003f00f1
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe0f08c3e03f83fe
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 16691999457
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 16691847477
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 16755847497
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ff30f8fc2ff0b0030f0b0f1f00b0fc00c00fc03c73c2
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 16819847497
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308c02f0080c200c40f100c00fcc3f30f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc3ecf08fc2ff0b003
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 16883847497
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08002f0080f100c00fcc3f30f1
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0033f0bfc230fb003
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 17139847497
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef0083c203c4c31f0c43f13ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffec00fcfe03f8cfe3ffbc3f
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 17779847497
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef0083c2f3c40f133c43f13ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffec0cc3fe33fbcfe3ffbc3f
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 16691847537
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe3ff80f10fc40fc00c03f00ff03c2
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 16691847557
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe03c43f100c00fc0ff03c2
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 16691847577
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 16755847597
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f03c2
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 16883847597
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0ff80fe33f8ffe0f080f10fc40fc00c03f00ff0c3e
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 17075847597
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe3cf8cfe0f0c0f10f080fc00c03300ff0c3e
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 17203847597
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0c333f8ffe0f0c3020f083fc00c00fc03c4c3e
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 17395847597
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fccffc03c4cfc00c00fc0ff03c2
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 17715847597
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fcc0f10fc40fc00c03f00ff03c2
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 17779847597
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe0fcc3f10f083fc00c00fc03c4c3e
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 17843847597
noncomputable def c2940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe3ff83f303c43c200c00fc0ff0c3e
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2940t⟩
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  decide +kernel
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 16695055237
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403000300cd
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 16695055337
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403000300cd
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 16695055437
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c0c3000f00cd
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 16695055457
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3f03fccff303c00c303000f00fc
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03373f1c3c4cf10fc4ff1
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8fc230f83c20f373cd3f373c2
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcffe33f83fecff80ff
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 16695055537
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e0f343c233f83f10ff00f100f003003c03f003f00cd
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 16695055557
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403000f00cd
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 16759063217
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203370cd300b0f100c003103c400d
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03fcc3e0f0b3c23f0b003
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 17399063217
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200340cdc3340f100c0c3000c70f1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf08c3e
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 16695071217
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f8c3e033403003c43c2
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 16759079217
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc230f803f0f0b0cd300b0f100c00f103373c2
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 17399079217
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00fc0ff30fb3c23f0b03330080cdc3340f100c0c30c3c43c2
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 16695095217
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf80cd00c033003c43c2
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 16759103217
noncomputable def c2953tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc40f310fcc43331000c3003000cc73331
noncomputable def c2953tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3343ff1cffc733f1303c403f10cfc40ff1
noncomputable def c2953tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2953tlll c2953tllr
noncomputable def c2953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0833c2ccf0b3cc2033083cc200f0830c233f37300230f340ccd3333403cd03f3730c2
noncomputable def c2953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2953tll c2953tlr
noncomputable def c2953trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff833feccff83cfe033f8ccfecf3f830fe0fcfb3f3e0ccfb3fc20c0fb303ecccfb30fe
noncomputable def c2953trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff303fc0cff00ffccf3f30cfc0f3f300fc3ffecfff8c00300cfc00ff
noncomputable def c2953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2953trl c2953trr
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2953t⟩
theorem c2953tlll_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tlll.values = true := by
  decide +kernel
theorem c2953tllr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tllr.values = true := by
  decide +kernel
theorem c2953tll_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2953tlll c2953tllr (by decide +kernel) c2953tlll_closed c2953tllr_closed
theorem c2953tlr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tlr.values = true := by
  decide +kernel
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2953tll c2953tlr (by decide +kernel) c2953tll_closed c2953tlr_closed
theorem c2953trl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953trl.values = true := by
  decide +kernel
theorem c2953trr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953trr.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2953trl c2953trr (by decide +kernel) c2953trl_closed c2953trr_closed
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 17399103217
noncomputable def c2954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3343ff1cffc733f100fc433f103fc73f3103cc43f310ccc40030cc0c00331cccc400f1
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0833c2ccf0b3cc2033083cc200f0830c233f37300230f340ccd3333403cd03f3730c2
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2954tll c2954tlr
noncomputable def c2954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff833feccff83cfe033f8ccfecf3f830fe0fcfb3f3e0ccfb3fc20c0fb303ecccfb30fe
noncomputable def c2954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff303fc0cff00ffccf3f30cfc0f3f300fc3ffecfff8c03300cfc00ff
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2954t⟩
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tll.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlr.values = true := by
  decide +kernel
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trl.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trr.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 16759119217
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33f83030f343f103343f000c00f003c43c2
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 17079119217
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0c0c3c200c00f10334c3e
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 17399119217
noncomputable def c2957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0ccc0cd0f34ff000c0cf003c43c2
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2957t⟩
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  decide +kernel
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 17719119217
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8f3e33f83330f080cd0f340f100c00f00fc4c3e
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 16695135237
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc4cf10fc40f1cf30fccc3c4ccc03330ccc030030c0c000c30303cc
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcffe0ffb3fe03fcc3ecf08fc2cff40fdc3f43fd0f08cfe
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 16695135337
noncomputable def c2960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c000c30300fd
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2960t⟩
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  decide +kernel
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 16695135357
noncomputable def c2961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f43c230f80f100c0c30303003d
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2961t⟩
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  decide +kernel
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 16695135377
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30f80fd00c0c0c03c43c2
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 16695135437
noncomputable def c2963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fccfdf3f43c2f0f00f100c3c3030f00fd
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2963t⟩
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  decide +kernel
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 16695135457
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8cfef3fbffdf3f43fd3ff43c2
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 16695135537
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e03f43fd0f08cfe
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 16695135557
noncomputable def c2966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403030f00fd
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2966t⟩
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  decide +kernel
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 16695135577
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe30f80fe0ff83fd0fc40fd3ff003030f0cfc03c43c2
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 16695135597
noncomputable def c2968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403030f00fd
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2968t⟩
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  decide +kernel
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 16695143217
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccfef3f83c23ff7ffd30fbcfd03f4cfd30f4030f0c40f1f0f43fd
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 16695151217
noncomputable def c2970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2970t⟩
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  decide +kernel
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 16759159217
noncomputable def c2971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ff30f8fc2ff0b0030f0b0fdf00b0f100c00f103f73c2
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2971t⟩
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  decide +kernel
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 17399159217
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcc3e3f0bfc2c0cc3c2c3f7c02c3c403030c00f103f73c2
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 16695175217
noncomputable def c2973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe3ff80fd0ff40f100c03f00fc43c2
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2973t⟩
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  decide +kernel
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 16695183217
noncomputable def c2974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe03f43fd00c00f10fc43c2
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2974t⟩
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  decide +kernel
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 16695191217
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 17079199217
noncomputable def c2976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe3cf8cfe0f0c3fd0f080f100c033003f4c3e
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2976t⟩
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  decide +kernel
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 17719199217
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fcc0fd0ff40f100c03f00fc43c2
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 16698247217
noncomputable def c2978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f80ff0f0803003c4c3e
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2978t⟩
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  decide +kernel
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 16701447217
noncomputable def c2979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3e03fc03003c43c2
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2979t⟩
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  decide +kernel
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 17991063217
noncomputable def c2980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20f0b0cd00340cd030b0f133c403100c303003c7cf1
noncomputable def c2980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30fcfceff383ce3f0bfc2cf38c03
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2980t⟩
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  decide +kernel
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 17991071217
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf080c203370cdc30b0f133c403100c303003c7cf1
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30fcfceff383ceff0800ecf38c03
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 17991079217
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080cdc3343c2c3c4cf100c303003c7cf1
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffff38c030f3b3ce3f3bc03
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 17991119217
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf370cd0f37ff10fc4ff10334cf1cfc00f1c3c0030c0c00f00fc3cf1
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfffc0c3033c0ffce0f38fcef00cc3f
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 17991143217
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43c230f403dc0f40fd33c40f1c3c4c3100c3030f0c7cf1
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff00cfceff38c3f0f38ccef3380ce3f0bfc2c33b3ce
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 17991151217
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf08cc203f70fdf30b0f133c703100c303003c7cf1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00f03f30fcfceff383ceff08c0ecf38c03
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 17991159217
noncomputable def c2986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c2c3c4cf100c303003c7cf1
noncomputable def c2986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfceff083cecf3bfce
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2986t⟩
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  decide +kernel
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 17991183217
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdffc40fdc3f7cf10fc40f100c303033c4ff1
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fffce0f38fcef00c0ff
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 17991191217
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c2c3c4cf100c303003c7cf1
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfceff083cecf3bfce
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
