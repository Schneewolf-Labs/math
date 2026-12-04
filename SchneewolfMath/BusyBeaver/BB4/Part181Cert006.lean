import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c813M : Machine 4 := unpackMachine4 16699421297
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e318d0000e0026cf0eb980038d0016601c6340059c6348b000000000602d938000180016638d22c0059d2348b0
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3db2000e8740004634615000148d1854000468c281016748c6340059c6918d00000000ca040005194281
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf6c8000382000b1a469340038e9a5d901ec01d3594002c631a4d000e38d18b40758071a4d000a38c6934002d231a4d
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ec000329c002c68c9d201d601d27a8002c6349b2000a00012380000009796000a38d26c8002d2349b2
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1241986) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73976349) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52348c6838d003a4691a46318c471880718d1800240018000), (unpackWindows 6 3 5 0xf6c80f601d6001c0028000), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1241986) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73976349) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 16699461297
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdf333c3100c3c3033300f1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 16699469297
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff230c8cfdf3f43f203c4fccff30ccc00c3c30f3330f1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfffffecff8ffec0fccfef3f80fe30fbc3ec3f83fe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 16699477297
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03fb0fec0ffff20fcb3f23fc8c3e
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 16699493297
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f3303cc00c3c3033333cc
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0fec3fb03f3fcbff230c83f2cfc8c3e
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 16699501297
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdcfc4ff1ffc7cfd
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f8c3e03f8ff230c83f2cfcbff2
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 16699509297
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcfdc3c4cfd30c8fccff30ccc00c3c30f3300f1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfe0ff80feffc8c3ec3fb3fe
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 16699517297
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff230c8cfdf3f43f203c4fccff30ccc00c3c30f3330f1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 19003365297
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c4ccc00c00ccc333ccc
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fc0fe3fcbff230fb0fe
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 20539373297
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd0f30fcc03c4ff00330cf000c00f00fc0ccc
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0ff8ffe30f80fe33f803f
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 20539381297
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc0370f100340cd00c4cccf330cf000c3c30f3c00f1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0fcc3e3fcbff203f8c320fc8fcd0f373cdff373f2
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 20539389297
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc8c3e03f80f100c0cf033303cd
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 20539397297
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc43cd3fc0ccc00c0cf00fc0fcc
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcffe03f8cfe0ffb03f
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 20539413297
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fc0fe30f8f3ec0fc3cd3f300f13fc00300cc0cf033303f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 20539421297
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf103c340c313cf30ffcc03cc4fff00c330f0f0000c030f03cfc0f0cc
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc03f003f8c03ff03fc33f20ffc83f320cf343fcd00fc8303e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 20539429297
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff03f83f230fb03f0f34fcc03c4ff000c0cf03330332
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 20539453297
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc8c3e03f80f100c0cf033303fd
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 20539461297
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0ccc
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3e03fbc320ff4ffdfff43f2
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 20539469297
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3fe03f8cfe3ff83f203c43fd333003033c0ff03f30c3e
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 20539477297
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0fc8fcc03c43f13fc0ccc00c0cf00fc03cc
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff3ffb03f03f8cfe0ff80ff
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 20539493297
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3fe30f80fe33f8ffe
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 20539501297
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc4ccc00c0cf03fc0fcc
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3fe30f80fe33f8ffe
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 20539509297
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc0fe0fc8c3ec0fcfcc03c4ff000c0cf033303fd
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 21819365297
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fc43f230f80f100c0ccc3f30cf1
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffe33fbcfe0ffbffe
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 24763365297
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0c33cf80fe330c0f10fc830c00c03303330c3e
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 25211365297
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30fbc3e03f80f100c0ccc3f303f2
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf30ff8ffefff8ff3
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 25403365297
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f10fc8c3e0f30fcc00c03f033300f1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fccff30ff8ffe33cf03f
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 891397357
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e03f830d00c0ccc03c43f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 891477357
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cc3fe33fbcfe3ffbc3e0fc8c3e03c40303330fcc0cf40fe
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1083477357
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7fcc0cc40f1f3303cc00c3c0c3330fcc
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff330f80fe33c83f23fcbc33
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 2619365397
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30f80fe03c403033303f2
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 6011365397
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0fe03cc3f200c0ccc03c4c3e
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 9019437397
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc00c7cf000c3c30fcc3ff0
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e03f83f23f34c323cc8c3e
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 15419365397
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcffefffbcfe03f8cfe0ff8c3e3fc43f203c40303330fcc33c7c3e
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 16699437397
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c8ccc00c3c30f0300f1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0fc8c3e03fbc3f
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 16699493397
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f0ccfc333f00c000c3f0303c03030cc
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf0320c3cbf0fdfcf3000f13c3f4f032
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fc00fe0c0fff3f200fc833f23cfc8303e
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 16699517397
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2f0c8cfdf3f4cf2ff33ccc3f33c0c00c3c3033300f1
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3cffc3f0cfff3ffff83fe3ff8cfe30f80fef3f8c3f
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 18811365397
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fccffef3f83fefff80fe30fbc3e03c40303330fcc0fc8cfe
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 24827365397
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbfcc0cc40f13333ccc00c3c0cfc30fcc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f03f80c33fc8c3e3cf83c3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2619397437
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 15419397437
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 1339437437
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff1fff3cfc3ff00f1f0f03f0cfc00f000c3c30c3c0cfc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3c0fe33f83f23337ccd30fbcfe
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 2619437437
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f13337ccd33f3cfc00c3c30f0f00f1
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0fe3fcbff230fb0fe
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 3899437437
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd03c80f1c3c4ccdf0f0cfc00c3c3030f3cfc
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f0fe0c3f30fffc8c3e0fcb3f23fc80fe
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 15419437437
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff13337cf103c4cf13fc7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3ffbffe0cfccfef3fbc3e0fc8c3e03f83fe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 16699437437
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fbcf20fc80fef3340f13337c3c00c3c3033f0cf2
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 20539437437
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0ff80fe33f8ffe30fbfcd0fcbccd0fc4ccd3f34f3e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 23099437437
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ffbcfe0ffbffe03f8c3e3cf80f23f37fcd0fc8cfe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 2619477437
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15419477437
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef0fc3f2f3f7c3230fbc3103c7c3c00c3c3033f0cfd
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1339517437
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4cfcf3f00f1f0f00fc00c3c3030f30fc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0fe0f3f3cfffc8c3e0fcb3f23fc80fe
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 3899517437
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c30f0f3cfc
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c0fe3fcbff230fb0fe
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 14139517437
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03f83f230f83ff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15419517437
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0fe0fc8c3e0ffc0f133f7c3c00c3c3033f3cfd
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 16699517437
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe30f80fe33f8ffe
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 20539517437
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffe0ffcfff03f8cfef3f43f230f83fe
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 23099517437
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8c3e03f8ffe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 123397457
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00330f8ff2ffc80fe0fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 315397457
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3f800330f8ff2ffc80fe0fcb0f1f037cfc00c0cfc03c73f2
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 955397457
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cc0feffc8c3ec3fb3f2f0343f203c403033f3cfcc3c4ff2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1339437457
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0df3340f133c4ff1cfc0cfc00c3030c3c0ffc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 2619437457
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f034ccdf33703103c4cfc00c3c30f3f30f1
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30f03fb0fe3fcbff230f8c0f
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 7739437457
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0c3cf0f3f3cf3c3ff000c3c30fcc003c
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337cf1ffc7c0d3cc7f31fff0c31f0c40f1
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efccbcf23f37fcdf0c83f2
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffe33fbcfe0ff8c0f
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 10299437457
noncomputable def c876tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f03c3cfcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c876tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc3c0c433fcfcff03ffcfc3f03cfcfccf3ff3c0c3f3fcfc
noncomputable def c876tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261180) c876tlll c876tllr
noncomputable def c876tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4f00dfc3c7fcf1fcfc4ff31ffcc4f3313f0c7fc31fccc400f1
noncomputable def c876tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccd3cf34f0cdfc334fccdfcc34ff0d3f037fc0d3cc37ff0d
noncomputable def c876tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c876tlrl c876tlrr
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c876tll c876tlr
noncomputable def c876trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc80ff2fc3cbfcf200fcbf332ffccbf0323ff37ffcdff0c800f2
noncomputable def c876trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3e003f8fc3eff0fbf33efc0f80c3e000f8303e3c0f83c3e
noncomputable def c876trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c876trll c876trlr
noncomputable def c876trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffbfffefcff80ffe0fff803fe0cff8fcfe3c3fbf0feff3f8f3fe
noncomputable def c876trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3cf30ffcc3c3f0f3f03ffc0f3c03ff00f0f03c330f
noncomputable def c876trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c876trrl c876trrr
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c876t⟩
theorem c876tlll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlll.values = true := by
  decide +kernel
theorem c876tllr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tllr.values = true := by
  decide +kernel
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261180) c876tlll c876tllr (by decide +kernel) c876tlll_closed c876tllr_closed
theorem c876tlrl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlrl.values = true := by
  decide +kernel
theorem c876tlrr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlrr.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c876tlrl c876tlrr (by decide +kernel) c876tlrl_closed c876tlrr_closed
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trll.values = true := by
  decide +kernel
theorem c876trlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trlr.values = true := by
  decide +kernel
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c876trll c876trlr (by decide +kernel) c876trll_closed c876trlr_closed
theorem c876trrl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trrl.values = true := by
  decide +kernel
theorem c876trrr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trrr.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c876trrl c876trrr (by decide +kernel) c876trrl_closed c876trrr_closed
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 15419437457
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337fcdf034ff1ffc4ccd33c7c3103c4cfc00c3c303ff3cf1
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffffe30fc33f0ff8cfef3fbc3e0fc8c3e03f8ffe
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 16699437457
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc0fef3c83f230f8c3f
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 20539437457
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc343f13037c0d33f0ffc00c00f003f00f1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc3fe3ff803f3cf80feff343f230f8cfe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 23099437457
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03fbc0d00c0cfc03c43f2
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 315477457
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00c0feffc8c3ec3fb3f2f0f43f203c403033f3cfcc3c4ff2
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 507477457
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030fc8c3e03f8c3d00c0cfc03c7c3d
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 955477457
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3e03fbc3d00c0cfc03c43f2
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1083477457
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330fc8c3e03f80f100c0cfcf3f3c3d
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1339517457
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdf0f4cfdc3c4c3103c4c3d33f00fcc3f003c00c3c30c0f3cfc
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc3f8c3e03f8ff20fcb3f2ffc80cf
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 3899517457
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf2f0f4cfdf3f7cfcf0c7c3c00c3c3033f00f1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cc3e03fbff20fc8ff2c0fb0fe
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 7739517457
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4ff1f0f7cfd3ff00f100c033c33f0cf1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffefff8ccf33fbcfe30fbc3e03f83fe
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 10299517457
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c43ffc003c430fc000c0333c0fcf033fc
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc80cf200fc8f3fd3ffc4f03d3c3f4fffd
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c888tll c888tlr
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3cfffe03ff83ffeffff8f3fefc3f833fe003fbf03e00cf80f3e3c3fbf3fe
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 14139517457
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fef0c83f230f8cff
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 15419517457
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03fbc3d00c0cfc03c43f2
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16699517457
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f7ffd0fc80f100c0cfc3ff3c3d
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fe03f8cfef3f8ffe
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 20539517457
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd0ff0ffc00c03f033f00f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffe33fc3ff03f8cfefff43f230f83fe
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 23099517457
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fe0fc8c3e0ffbc3df3f4ffc00c0cfc03c7ffd
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 59365477
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfe03f8cfe0ff83f230f8ffc00c0cfc03c7c3e
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 2619381497
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700df3f003100c3c3033f3031
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 2619397497
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf3f003100c3c3033f3031
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03fb0fec03fff20fcb3f23fc8c3e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 2619421497
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59b2318d0016601c6340059d1918d0016638c63400038009bbc00000000603053800018001671a322a2fb980038d0
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe0a000e8740003234615000118d185400031542813df00000a04000000328100011a30a04f7c0074615
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c897tll c897tlr
noncomputable def c897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f828000382000f1a3157407b8e8cde101ee38d19b4002b231a4d3df601c6934002d191a4d000a38c6934002c631a4d
noncomputable def c897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ee000309c002c6349b2000b462a7480028e349b2000a000123800000097963df601d26c8002b2349b2
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1241986) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85502493) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x231a32341c6801d2318b2311c634644038c68ca31400240018000), (unpackWindows 7 3 5 0x7becf7c00f7000f7c140028000), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1241986) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85502493) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2619437497
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0f13337ccdf3f303100c3c3033f00f1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f03fb0fe3fcbff230fbc0f
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 2619461497
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3df3f303100c3c3033f3c31
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e03fb0fecfc8ff230cbc320fcbff2
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 2619469497
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb3fd30c8cfdc0f70fdf3f40f1fff3031f3f0030f0c0cfc3ff30f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccf3ff83fecffbffe33f80fec3f8c3e3fcbff2f0fbcfe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 2619477497
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7cfc00c3c3033f3031
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2619493497
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcffc0cfcf3f03f0cfc0cf000c3c30f3c0ff0
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f4ff1ffc703dc3c43f1fff303103c73f1
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c902tll c902tlr
noncomputable def c902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fb3f23fcbff2fff4c320ff73fd3ff43f2
noncomputable def c902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccfcff8ffe33fbcfe0ffbffe
noncomputable def c902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c902trl c902trr
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902trl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902trl.values = true := by
  decide +kernel
theorem c902trr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902trr.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c902trl c902trr (by decide +kernel) c902trl_closed c902trr_closed
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 2619501497
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1f3f0ffc00c3c3033f3ffc
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc703d
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff230fbc3e0fcb3f23ff7ffd30c8ff2
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33f3fe33fbcfe0ff8ffe
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 3899381497
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc037cfc00c7c3000c0c3033f00f1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef03fff230f80fe0fcb3f2f33703230c8ff2
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 3899397497
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337cfc00c0c3033f00f1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03fb0fe003fff20fcb3f23fc8c3e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 3899429497
noncomputable def c906tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x85b8400034d6152610000d3581db8400034d6000070002db440000000000c009307000003006de1c00000c01b7950000c94c
noncomputable def c906tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3140476e13d93db7485b84f64f6dd076e14d63db741db85358f6d9216e14d63db640001cf64f6d9216e14d63db74
noncomputable def c906tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31363160932) c906tlll c906tllr
noncomputable def c906tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2d11c09524c000007021db7800001c0801db0034d6851db780003587616de0000d61d7952400d35a15b85b0034d685
noncomputable def c906tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1db79358f6559b7950d358f267952400d684c800004d63d91e0000193d91c08000500000b0e00000000b445800003d93d91e
noncomputable def c906tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1492535042) c906tlrl c906tlrr
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 371961347757597) c906tll c906tlr
noncomputable def c906trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1db8434d63dba16de3d93dd660001c34d63dba16de4d63dd661db7800d3556a16de0034d55a1db79358f759876de3d93dd66
noncomputable def c906trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6e16c00d685ea16e164f64f6e0076c00d685e8000764f64f6e0001d63d93db876e158f64f6e85b8563d93db876e164f64f6e
noncomputable def c906trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 588105798487918) c906trll c906trlr
noncomputable def c906trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x76cf64f661801db4d63d9866e16d358f661801db64f7617a6e16d63d985e801db58f7617a6e16d63dd85e9b85b64f7617a
noncomputable def c906trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6e16d93d978fdb85b58f65e3f0076d93d978fdb85b0d359e3f795240000303c01db00001e2f0076c34d678fc01db58f65e3f
noncomputable def c906trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 484176991345030) c906trrl c906trrr
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2041602007418) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 588093990361430) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x193d958f6434d60034cf64f4d63c000b0000c0000), (unpackWindows 11 3 6 0x216e11db8616de1db79b85b0076db79554931e5490001c0000), c906t⟩
theorem c906tlll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlll.values = true := by
  decide +kernel
theorem c906tllr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tllr.values = true := by
  decide +kernel
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31363160932) c906tlll c906tllr (by decide +kernel) c906tlll_closed c906tllr_closed
theorem c906tlrl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlrl.values = true := by
  decide +kernel
theorem c906tlrr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlrr.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1492535042) c906tlrl c906tlrr (by decide +kernel) c906tlrl_closed c906tlrr_closed
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 371961347757597) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trll.values = true := by
  decide +kernel
theorem c906trlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trlr.values = true := by
  decide +kernel
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588105798487918) c906trll c906trlr (by decide +kernel) c906trll_closed c906trlr_closed
theorem c906trrl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trrl.values = true := by
  decide +kernel
theorem c906trrr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trrr.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 484176991345030) c906trrl c906trrr (by decide +kernel) c906trrl_closed c906trrr_closed
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2041602007418) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588093990361430) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 3899461497
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7c3000c0c3033f00f1
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef03fff230f80fe0fcb3f2f3f7032f0c8ff2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 3899469497
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7cfc00c0c3033f00f1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 3899477497
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0fe303cc3ecfc8ff2ffc80fe
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 3899509497
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7cfc00c0c3033f00f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 6267365497
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4ffc00c0cfcf3f3ffc
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbc3e03fbff20fcb3f23fc8c3e
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c911tll c911tlr
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00f00cf0333ffbcfe0ffb3fefffb00f
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 7995365497
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8cfc00c0c3cf0f3cfc
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00f0feffc8c3e03f8003
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 8315365497
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0303f8c03003c0f10fc8c3c00c003c33f0c3e
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 8955365497
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80fe03c43f230f8f3c33f0c3c00c03300cf0ffc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fff3f03fcf3fccccf33fcff0f
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 9019373497
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c340f133c4ff1cfc0cfc00c3030c3c0ffc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cffefffbc0f33fbcfe30fbc3e03f83fe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 9019381497
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340f1c3c700df3f003100c3c3033f3031
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e03fb0fecfc8ff2f334c320fcbff2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 9019421497
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430d00c40f10037ff033f3f3000c3c30f3c0ffc
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf03fbc0ffc3c3f230f8c323334fcd3cc8f3e
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 9019437497
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd00c40f13037ff033f3f3000c3c30f3c0ffc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3cf3e03f83f230c8f3230f800f
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 9019461497
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fbc0f0fcbcfdf0c8c3ef0f40f130f4cfc00c3c30f0c4cfd
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 9019469497
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaf2005975400380165d53af200597572bcbe6facc000ef9beb30ebcbe6facc0000000ca04ebca5efacccaf20026af0003a5efacc000e0026ad000000001803af200006032bc80001803af20026af32bca5efacc
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25ef99ecae200012380000009696000a00012380003df3382000137cce08eb8800048e5e56000e3972bcbe765d501d6000e394003be765d53af297d97572bca5f65d53af2f9d9754000012d382
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979330517) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1795812fcda5e560003368075812fcda5e560025f1b2bccdf37ae01d60025f180758000cda000f37cdeb8ebcbdf37aecaf2f7cdebb2bc812f7ae000e04bdeb8ebc812f7ae000ef7cdeb8ebccdf37ae
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x179acdf3b3f5e6af7cecfc07acdf3b3f5e6a04becfd79a8000b2701ea04becfc07abdf3b3f5e56f9be799795a5ef9e601d6f9be799795cdf3cda5e56f7cf368075cdf3cda01d697be79807a8000b27
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31606127834) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65468830) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x137cdef9be6f4bde04bc0048000), (unpackWindows 6 3 5 0x32bc9d795e5603ac0038000), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979330517) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31606127834) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65468830) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 9019493497
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d0fc83f100f4c3d33f0ffc00c00f003f00f1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f0ff8ffe3cf80fe33f8c0f
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 9019501497
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230f4f3d03f40f100c0cfc3ff03f1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3fe3cf80fe33f8ffe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 9019509497
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e03f8c3d00c0cfc03c43f2
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 10299365497
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f80fe03c403033f03f2
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 11963365497
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc8c3e00c0cfc03c40fe
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 12603365497
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230f8f3e3ff00f100c00f033f03f1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0ff8ffe00cfc0f
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 12667365497
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f0fc8c3e00c0cfc03c40fe
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 14139381497
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c037cfc00c3c3033f0031
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 14139397497
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd33f3cfc00c0c30f0c00f1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0fe00ff03fffc8c3e0fcb3f23fc80fe
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 14139421497
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030343cfc000c40c313ffc3fff0ff3c0f3f0fcfc030fc
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd3ff34fccd0cf34f3cd0c334f0cd0cc340f0d0fc343ccd
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc00fe3c0fcfc3f00fc8303e0f0c833320fcc83c3e
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14139429497
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33430fc0f3f000f1ff3c3f3f0000c3f030fc3c3fff0
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc0cfe3c0fcf33f0ccf83f3e3ff3403f20c0f800fe
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 14139461497
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef0fc3f2f3f7c3230f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 14139469497
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3aa5eb9e43ceabcae790003a5eb9c4000ebcae710f3aa5eb9e4000e00266d0f3a80099bc00000000600f3a8000180acea0000602b3a80099bc
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9696000097ae278002800048e3cee000123ab3b800048e000004b4e080003d713820000000ca040798003bd59d66000ef540006571382
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970690435556) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79a5ebcd69d6697af358003e5795ce3ceb95e573ab3ae5795ce000ef5e5738f3abd795ce000e04bd738f3a812f5ceacea04bd73ab3abd795ce
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79e579aaf9d6795e6abe759812faaf01e6f5e6abe759bd79aaf01e60002a9e7598000aa79d66bcaf35807980097de9d660025f78079812faaf
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32664370390) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49461406) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e5ebc812f5e5697ac0048000), (unpackWindows 6 3 5 0x2b3a9e759d6603cc0038000), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970690435556) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32664370390) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49461406) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 14139477497
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f230f80fe03c4cfd00c3c3033f3cfd
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
