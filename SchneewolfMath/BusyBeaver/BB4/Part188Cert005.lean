import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c814M : Machine 4 := unpackMachine4 4909447337
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c203f3000f1033c400cc000c0033003cc003cc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cfcc3ff30033c30f300cf80f3e0c0cc3cf3
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 4909447357
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c43310f333ccccc73f003330f000c00f00fc30cc
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08cc2030b0c20f0b0020c08ff10fc73f1000b302
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc33300ccc333ccf0fe0ffb33ec0f833e03fb3fe
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 4909447397
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e58131de10000000ca0400053b1281339604c7784000269d89800000000601cbc0009898c33000262600670009a2c
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d77263bbae019c0001638067263bbaec49c98eeeb800000653025e1804c7785cbc0000302c3300000c080007625302
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222703119841) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x353b1717660c000120cce58000483000c000dc5dcbc0009652c49c0025719d7700095c6019c9a757197830000483
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x339604d31de4eb813176fbbae04c5dbd789013176fbb96000309d7860000c27000c04d3aecceb813176f
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535507102759) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974651304242) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9a7409a53b1026200240018000), (unpackWindows 15 3 5 0x18661cbc5dd793ae675d7893aeec49c03397865dcb9396672c0030000), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222703119841) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535507102759) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974651304242) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 4909447477
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0cf30fbc3e30cc0f10f08cfc00c00fcf3f003e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 4909447497
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2c00b3f13fc43c2c3c70fc03c70f000c00f003f03f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf30cf3fe00cf0fec0f80fe0ff8c0f
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 4909447557
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2c00b3f13fc43c2c3c70fc03c70f000c00f003f03f1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf30cf3fe00cf0fec0f80fe0ff8c0f
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 4909447577
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3303c403003f03c2
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 4909447597
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc4cffc003c433f1003f0c0fc000c0c0f003fc00ffc
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff8c0fe00ff8c3fe000f8c03e3000803c203f0800fe
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0ff30ffcf3ff300fcc33f3c00cc3033cc0cf33f3
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfccf3c0fcf0ff3c03cf0033c30cfcc33c33cf
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 4973495217
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cd0fc73f103340f1c3c733000c03303cc0cf1
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0f83c2cf08fc2cc080c2000b0020c0b0c2
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333ccc330cccf330ffb3feccf80fec3f8033
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cf0c3cf0f3fcc00f303c0cf
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 4973575217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0b0020f083fd03f70fdcff73f1c3c43f13fc00300fc33f003c4ff1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf00cc3fecff80fe00fb03ec3f8c33
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 3891847217
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c03e03f83fe03c43f100c00f00fc03c2
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 3895047217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3e033c03003c43c2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 3962247217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8003003c0c200c00f100083c2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 4026247217
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f00080c200c003103c43c2
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 4602263217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc00d033403100c0c3003c4002
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 4602271217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f8033033400200c0c3003c40c2
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 4602279217
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f8033033400200c0c3003c40c2
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 4602295217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30800cd0000800f1000c0303000cc00cf1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c003300f08003e00cf8000f
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 4602303217
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c00cf000cc03c2000f8000f0030800cd000080331000c03030003c40cc2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 4602319217
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203343cd0008ff000c0c3033c00f1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300f80fe0ff8333
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 4602343217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080fd00080f100c0c30f0c4c3d
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fe00f80fe33f8033
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 4602351217
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0fe00f8c3e00cc00203080f100c0c3003f43c2
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 4602359217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3f4002c00b0f100c0c3003c40fd
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003cc0f033c03e0f0b3c23f08033
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 4602375217
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3fe00f80fe00cc0c203f400203c403030c03f00fc43c2
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 4602383217
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0ff803e03f803303080fd00080f100c0c300fc43c2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 4602391217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f803303f400200c0c3003c40c2
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 4666247217
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e03f803300080c200c0c3103c43c2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 3965447257
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8003030c002030803100c000c03c43c2
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 4029455217
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f80c3003403003c43c2
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 4605447237
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc030c0c00c303000300cc
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3c43c2cf0b0f13f33fcc03c4cf1
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33ffbffe03cc3fe00f80fec3fb3fe
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcfccff3ffcf0cf
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 4605447337
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03cc0f100c000c30303c2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 4605447377
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f80f303c403030303c2
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 4605447537
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3fe0f0803e03f80f3
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 4605447577
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f303f83fe0fcc0f10f08cfc00c0c3c3ff003e
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 4605447597
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f80f303c403030f03c2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 5184647217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3c0cf0f0803003c4003
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 5248647217
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c0c200c003103c43c2
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 5312647217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf000c00f000803003c43c2
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 5824655237
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08033003c0f100c0c3000300cd
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 5824655257
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f0803300c40f100c0c3000300cd
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 5824655277
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c40cd00c0c300030002
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 5824655377
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c40cd00c0c300030002
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 5824655477
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c033cf08fc2c0ccc0203370cd03c403030c003cc3c43c2
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 5824655577
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c40cd00c0c3000f00c2
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 5824663217
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f0803303c400d00c0c3000c40cd
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 5827871217
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038033003c0cd00c0c3003c43c2
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 5831071217
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2003803303c40cd00c0c3000c40c2
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 5834271217
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 5837471217
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038033003c0cd00c0c3003c43c2
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 5843871217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038033003c0cd00c0c3003c43c2
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 5847071217
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2003803303c40cd00c0c3000c40c2
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 5850271217
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f033400200c0c3003c43c2
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 5853471217
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038033003c0cd00c0c3003c43c2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 5859871217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8033003c0cd00c0c3003c43c2
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 5863071217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230340cdc3340f100c0c3030c70f1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033c0fecf08fc200fb0fe
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 5866271217
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c0333f0803ec0cc3c2c334c02c3c403030c00f103373c2
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 5869471217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203370cd33340f100c0c30f0c30f1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0333f0803ec0f8c33
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 5875871217
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00f8033003c3f103340f000c0c3003c43c2
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 5879071217
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8033003c0cd00c0c3003c43c2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 5882271217
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e00cc00f03340c200c0c3003c43c2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 5824679217
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003c0cd00c0c3003c43c2
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 5824695297
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf100337330ccc030330c003c43330cccc33030000c0303000cc0300c
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c000f033ccccf300c3cc033003cc03c203334cccd000ccc0f3
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 5824695437
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033cffc0c3cf0f0f3c
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccdfff00f10337ccd
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c3f300cc33303cc00f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 5824695477
noncomputable def c877tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x184000dc7cc0c54b003717180064000dc7cc1031500000b0c0000000000c00b1890000030040c2400000c01231500000b0c
noncomputable def c877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c54371738b5840c0000dc2540c54371738b552c60000dc2561031c5ce6d51b48c71739b540000000031404640c0000dc25
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110004605786964) c877tll c877tlr
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x60371f421db48c0000d5730184000dc31fcc6d200370c5f006400000303c00060000d01761030000355cd52c60000090348c6c371748e8000071f8586200001c7e1606800180dc7e1413152c0000180800000031460240c6c371748e8640c00000903
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26001006913) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x371f0037037170000c0000), (unpackWindows 15 3 6 0x1231b40c6c001848c55031531b48061000641b48c61030640c3152d52c6000180000), c877t⟩
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tll.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tlr.values = true := by
  decide +kernel
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110004605786964) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26001006913) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 5824695497
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd033c7f33c003c400cd0ccf0303cfc0f3f030000c0303000cc0f33c
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c000f3f3cffcf300c3cf0f3fc3cff033000ccf033003cc0cf3
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 5824703257
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc20330b0cc2c033700f10033430c230cc40331c0cc4300c000c03030300c400f1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cfc0c3cc00f00c3cc30fc03cf0033003ccc3c200f0b03c2000cc000f
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 5824703277
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3308ccc23000800cdc03340cc2003c7033130cc4300c000c0303000cc700f1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033f030f0003c030f30c3f0033003ccc3c200f0b03c2000cf00f3
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 5824703437
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f1f3f0ffc3cf3f3c33f3ffc
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdfc340cdf03430d3c34ccd
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0f30f080330ccc3f3
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 5824703497
noncomputable def c882tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2abae2789b8b42b89e26e2d0a80789b8aaeb87626e2d0ae1d89b8aaea000163390a800058c00000000602ab4800018083120000602aba80789b8
noncomputable def c882tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaea01e1cb57558003c258556000f094d060003c25aaeb89e1732d0ae2785ccb42a01e1732abae1d85ccb42b87617300000003281
noncomputable def c882tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936281728460) c882tlll c882tllr
noncomputable def c882tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b9876370790ae27872d01a001e36c406b61d8dc1e42b8761cb6abae27872de42a01e1cb6abae1d872db42b8761cb6d0ae27872d
noncomputable def c882tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85573c3b154d683b0ec553720ec3b155755cf0ec5537203c3b155755bb0ec555d563c3b1561558f0ec5535a03c3b156155bb0ec55
noncomputable def c882tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28825849281) c882tlrl c882tlrr
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095195518765) c882tll c882tlr
noncomputable def c882trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd684f13c5500000194c08d683b13c555d573c4f156155cf13c5535a03c4f155755bb13c5537213c3b1557558f13c5585563c4f156155bb13c55
noncomputable def c882trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8556000eb8c068000060f000c000e05d7558003ae35d56000120e1558000483000cec6ed680034f1bb5a000cec6edc8d060000483
noncomputable def c882trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 821149250) c882trll c882trlr
noncomputable def c882trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d563c4eb8d755cf0eae385573c3ab8cd684f0eae35d56ec3ab8e155bb0eae35d563c3ab8e1558f0eae335a03c3ab8cd683b0eae3
noncomputable def c882trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ad89e21bcd684f13ae301b801e21bc06b61d886f35a0ec4eb8d755cf13ae335a03c4eb8d755bb13ae38556ec4eb8e155cf13ae3
noncomputable def c882trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709773027) c882trrl c882trrr
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 947040303843) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 921353382997) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e30ec00789e26ec4c789cf0e761c3c380018000), (unpackWindows 13 3 5 0xdc01adc856d0ad57537206b400681a0c8556baac0030000), c882t⟩
theorem c882tlll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlll.values = true := by
  decide +kernel
theorem c882tllr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tllr.values = true := by
  decide +kernel
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936281728460) c882tlll c882tllr (by decide +kernel) c882tlll_closed c882tllr_closed
theorem c882tlrl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlrl.values = true := by
  decide +kernel
theorem c882tlrr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlrr.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28825849281) c882tlrl c882tlrr (by decide +kernel) c882tlrl_closed c882tlrr_closed
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095195518765) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trll.values = true := by
  decide +kernel
theorem c882trlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trlr.values = true := by
  decide +kernel
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 821149250) c882trll c882trlr (by decide +kernel) c882trll_closed c882trlr_closed
theorem c882trrl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trrl.values = true := by
  decide +kernel
theorem c882trrr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trrr.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709773027) c882trrl c882trrr (by decide +kernel) c882trrl_closed c882trrr_closed
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 947040303843) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 921353382997) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 5824711257
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c080cdc334302c0c40f100c0c3030330f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf00cc0f30f0b3c23f0b0f3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 5824711277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdc00830203c70f100c0c3030300cd
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033c0330f0b3c23f080f3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 5824711297
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0cd0c0b30203c70f100c0c3030300cd
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033f033cf08fc200cc0f3
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 5824711477
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0cdf00830203c70f100c0c3030f00cd
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0f3c3cc00fff080330f0b3c23f0b033
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 5824719217
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3330f08033003c0f10334cf000c0c303fc03cd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 5824735277
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf08033c3f70f103f4c0c00c0c3003c7002
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 5824735477
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080fdc3f40f100c0c3030f30f1
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc2ff0b033
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 5831143217
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403dc0f4c3df0c40f100c0c3030c70f1
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c033003c0cf033b0ce0f0b3c23f08cce
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 5834343217
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x230f40fdc3f40f100c0c30f0c70f1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cccecf08fc2c038033
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 5837543217
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c0c30f0c70f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c033cf08fc2333800f
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
