import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part147
noncomputable def c0M : Machine 4 := unpackMachine4 1037148557
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33030800e033400d0c3400203c4ccc00c40f000c0c3030303f1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2304668557
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0c3400203080f10fc4c0c00c00f0333000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4864668557
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0c3400203080f10fc4c0c00c00f0333000d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1038588557
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3803300c830d03340f20fc4ccc03c40f000c0c30303000d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1038748557
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f130c40f10fc4c0c33300f000c3c30c3c3ccc
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033c0c80f2c3c8f0d333430dc034c0dcc34032
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 542748557
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0300c800ec0380f10034c0c00c3c3030c4ccd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1182748557
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd000cb330dcc034330d0c3373031003c4300c000c0f0300c0c4000d
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333ccccf303333338303300ccc00ce30338ccf2303c80cf2300380cce
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 574748557
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300d00034300d0f3c430f1cc3c73cf1cc0c4f30c0c0c4300c000c0f0303c03000f1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc30330c3cc30c30c033e30cfb30c330cc8c03200ccb30cdcf03430cd000c8c03e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1214748557
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3400d3334c3100c3c3030300f1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 447068557
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c3c300313cc000c00c0c300cc0c0c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e03340320cc833e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1029468557
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc00e03383cd00340cd00c83310330031003003030c0cf030300f1
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1032668557
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc00d0f34032033033100c0cf030300f1
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1035868557
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c330f34032003833103c4c0c00c0cf0033000d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1045468557
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c40cc0f303313fc0c0c00c033033c0f0c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc0ce0f340320cc83ce
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1061468557
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30cc00d0f34032033033100c0cf030300f1
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1064668557
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4331ccc4f3130300cc00c0cf0f3c30cc
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf03203fb0fecf34fcdc034c0d0f34032
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1173468557
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300c80f10034c0c00c03303c30332
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8898268557
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300c80f10034c0c00c03303c30332
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 797508557
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333000800e0c38f0d333400d33c4ff13034fcd
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 829508557
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cc33e000803e00ccf0d333400d33c4ff13034fcd
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 772708557
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33ff03030f0c03c3cf000c3c30fcc03f0
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcd000830e003430d3cc40f10fc4ccd
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 775908557
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccd000830e30c40f100c3c30303000d
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 779108557
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc30e00cc0c23334002003800d03c4cf1f030030f0c0c0c30c4c0d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 782308557
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e33340020c380f10034c0c00c3c3030c4c0d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 788708557
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 791908557
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0020c0830e0334ccd3cc40f10034fcd
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 795108557
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 798308557
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 804708557
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300083020cf83cd03c400d3334fcd
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 807908557
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80330008c0d333403e33c4c3103c4c0c00c3c30f03000d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 814308557
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400df034ccd30c7c3100c3c3030300f1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 820708557
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30ccc03c3cf000c3c30fcc3ff0
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcd000833e003430d3cc40f10fc4ccd
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 823908557
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0020cf8ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 827108557
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccc03e00080c20cf8f0d333400d33c4ff13034fcd
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 830308557
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f833e00ccfcd3034f0d3334002
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 206788557
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c300c800e0c380f10034c0c00c3c3030c4ccd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 590788557
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c0320034ccd3f3430e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 846788557
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f1003700d30c7c3100c3c3030300f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033303830ec0c8c32f0cb30e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1230788557
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccccd00c830e30c40f100c3c30303000d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 94788557
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0320c38ccd3cc40f10034fcd
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 158788557
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7fcc00c7f0c3033c0c3c33ccc
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c40tll c40tlr
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00e0c380320f34fcd0cc80cd3034f0d3fc4f3103c4cf10034ccd
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 222788557
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3800300c83320038f0d333400d33c4ff13034fcd
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 414788557
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0320c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 478788557
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc31ff30031fc33c0c3c33cccffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380030cc8fcd00c800e0334c0d3c34ff103c4cf10034ccd
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 542788557
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0320c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 606788557
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0320c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 734788557
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c31fc33c0c3c33cccffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330cc8fcd00c800e0334c0d3c34ff103c4cf10034ccd
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 798788557
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0320c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1054788557
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30ccc03c3cf000c3c30fcc3ff0
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcd00c830e003430d3cc40f10fc4ccd
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1118788557
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0320c38ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 1182788557
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c800e0c38fcd3034f0d3334032
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1246788557
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc0320034ccd3f3430e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 238788557
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f1003700d30c7c3100c3c3030300f1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcf8c03c0f833ec0c8c32f0cb33e
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 878788557
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c400d3334c3100c3c303033c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0cbc3e0cfbf3e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 126788557
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc7cccff30f0cf03030cfc3000cf3c3ff03cc003030c3c30fcc0c0c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc300f833e00c8ccd3f343323c3400d3034cf13cc40f13fc40cd
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 190788557
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0320cf8ccd03c400d0c34fcd
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 254788557
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8fcd03c400d3334032
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 446788557
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0320cf8ccd3cc40f10034fcd
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 510788557
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331ff30c31fc33c0c3c33cccffc3cf03fc3f3000c3c3033c0c0c
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc8fcd00c803e3334c0d3c34ff103c4cf100343cd
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 574788557
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c300c833200f8f0d333400d33c4ff13034fcd
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 638788557
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0320034ccd3f3433e
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 766788557
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0320cf8ccd03c400d3f34c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 830788557
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e0cf8ccd0034c0d3c34fcd
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1086788557
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30cccf3c03f000c3c30fcc3ff0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcd00c833e003430d3cc40f10fc4ccd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1150788557
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f340320cf830d03c43f10034ccd
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1214788557
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f20cf8fcd03c400d3334032
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1278788557
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03ccfcd03c400d3334032
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 95108557
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03303403200380f133c4c0c00c3030f03000d
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 127108557
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fcc3c3000c303030c3330
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330f0cfc3030cc030c0cf03330c
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c34ff130c40f133c400d
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03030c33e00c833200f8c03
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 130308557
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00c800dc0340cdc0c40f100c0c3030330f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3ccc8f3230cbc320ccbf32
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 735108557
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33c0c3c33cccffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc30e00ccf330cc8fcd00c80cd3034f0d333400e
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 767108557
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccc0323334fcd0cf80f13030f0cf3c0030f0c3f30ffc000d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 233508557
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c300c8c0d333403e33c4c3103c4c0c00c3c30f03000d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 783908557
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e33340320c380f10034c0c00c3c3030c4c0d
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 799908557
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3003830e00ccfcd3034f0d3334032
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 809508557
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f300c8c0d333403e33c4c3103c4c0c00c3c30f03000d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 815908557
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c8c0df034ccdf0c40f100c3c30303000d
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3303cccf33cfbf3e30fbc3e0cf8c33
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 838308557
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f3303403200380f133c4c0c00c3030f03000d
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 870308557
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03030f0c33c3cf000c3c30fcc0ff0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f833e3cf803233343cd3f34332
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 873508557
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd30340f133c7cf1f030c3100c3c303033c31
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33e3cfbf3e00f8c3e3337ccd00cbc3e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3459108557
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3730d03370cd003700d03c70f1cfc430d
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf32fcc80f3f0c833200cb03230cb332
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0ff3ccc0ff03ff0f
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10269228557
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c403100c0c303033031
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0e003f00203f70fd0008c02
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 23069228557
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c3030300f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00ff0c2c3f4c020308cc2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1069228557
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4ccc00c0c303033031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccc230fb0fd0cf733d03f4c02
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 10301228557
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c3030300f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033f302c3f4c020c08f02
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 23101228557
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c3030300f1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3e03ff3c2c3f4c020f08fc2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 435948557
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc40cc0f30ff000c0c3033c0c0c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfe3ff8c0200f40fd0ff4c3e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 8256748557
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c03d00c0c0c03c4c02
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 10816748557
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc0300f400200c0c0c03c4c02
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 22336748557
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c03d00c0c0c03c4c02
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 23616748557
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030b003300c03d00c0c0c03c4c02
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1027948557
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7c31f030c3103c7cf0c033c3000c303033c0c0c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0cfc0e300bc0233383fd3ff4cfd30f7c3df3f7ffd
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1031148557
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b0330ff73fd300b0f100f4c0c00c0cf003c703d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1043948557
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d0c30f0c00c4ff00030f3000c0c3033c0c0c
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccfcec0cf3333038f0e0ff4c023c08cce
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1059948557
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f100f4c0c00c0cf0f3c3c0c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8c020ff4ffdfff7c02
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1063148557
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe3008ffdfff7c02f0f40f100f7cf000c0cf030303fd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1066348557
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfef00bffd300bc3e0ff40f100f7cf000c0cf03030ffd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1075948557
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffec0ccc0200f43fd33f83cc0cc4ff000c0cf030300f1
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1079148557
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff4c0233f80f100c0cf0303003d
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 8896748557
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330080f100f4c0c00c03303c30f02
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 11456748557
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03303cccf300f4c0200c0c0c03c4302
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 24256748557
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc0ff00f4c0200c0c0c03c43c2
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1165868557
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c40f10030c0c00c0c303cc030c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c0e3008f023308f0e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1069868557
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d3330fcc00c4c0c0c30f3000c0c300030f0c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333308fc203f4c023c08c3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 23169548557
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c20c0c03d00c0c0c03c4c02
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1070668557
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f100f4c3df030ccc00c3c303033ccc
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3ef3f4c323cf7f3d33f7c32
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1070828557
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40f100f7c3d3333ccc00c3c303033c31
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8c32fcf4cfdf3f7c32
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 386348557
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0303c4030303003d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 565548557
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c803d0ff4c3e0cc40cc0f30ff000c0cf030300f1
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 9538348557
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30cbc0303c4030303003d
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2306348557
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c7cf1f030ccc00c30303033ccc
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf2f3cbc33fcf4c32f0f433d3cf7c32
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 8706348557
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3233cbc3303c403d00c0c0c333033d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 9986348557
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7ccc00c0c0c33300f1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc323cf7f3d30c8cf2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 12546348557
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00ccc3233cbc3300f40f10fc4c0c00c00f0333033d
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 17666348557
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0cbf3d30c8cf20cf40f100f4ccc00c0c0cf330f3d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 18946348557
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbf3d30cbcf20cf40f100f4ccc00c0c0cf330f3d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21506348557
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3233cbc3303c403d00c0c0c333033d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 25346348557
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f100f433d3330fcc00c03f030300f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3fcbc330fcccff
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1173548557
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c40f10030c0c00c0c303cc030c
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce30c8f323038fce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1205548557
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3200f43fd33f83cc0cc4ff000c0cf030300f1
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1208748557
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f803d00c0c0c03c43fd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 10178348557
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d00c0c0c03c4c3d
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf230cbc3233cbc33
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1295468557
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f3130300cc00c0cf0f3c30cc
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 10255468557
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c03d0ff4c32033033100c0cf030300f1
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 16655468557
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f3130300cc00c0cf0f3c30cc
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc32333bccecff4ffd00f703d0ff7ffd
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 20495468557
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc03d0ff4c32033033100c0cf030300f1
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 21775468557
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff103c4cf1ff303cc3f303313333c0c0330ff000c0cf03033ccc
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3338ff2ffc8fce33c8c32f0c8f3d30f433d0ff7cf2
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 23055468557
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f3033103c4c0c00c0cf03fc00cc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccce30c8cf23fc8fce
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1327468557
noncomputable def c128tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x92dd49521b4b7525400500b6cc0001dbde3c000a6f78f216400060cad90001832b400003000000000c02140000300005000183000002cc24
noncomputable def c128tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2165dbd788ad976f5e200169be77885900b5e22b6402d78886400b89d2b9002e274009be949521b6fa5254aedbe94950015dbe778
noncomputable def c128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187715506772) c128tlll c128tllr
noncomputable def c128tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x9869bdeccb6ba6f7b32dac02f0b426176f7b32daddbdecc864a6f8a92b929be2a4ad9a6f5e22191dbe2a4ae476f8a9098402f0b4
noncomputable def c128tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x98401ad65b6b006b594002948f252610036506dac00d9410002db2454002f9c9150002cc1404002f785010000062454001d48f25
noncomputable def c128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c128tlrl c128tlrr
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143455410056) c128tll c128tlr
noncomputable def c128trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x21b6f795adaedbde56b6dacb89991261be26646daef89991009bde5614024bc1585b6b2d7b594986f5ed65b6bbd7b594984b89991
noncomputable def c128trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x21ccb76f4aaf32ddbd2a1b4000b1aaed0002c6803cb76f4a261a52ced6dae94b3b5aed2f056b4985d4b3b5b6b752ced4024000b1a
noncomputable def c128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144766145965) c128trll c128trlr
noncomputable def c128trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x955dbe97ab5576fa5ea1b69beb5eaeda6fad7802402e16eaed00bad7a1b5dbeb5e873be9bd2abcefa6f4a86d00bad7abb5dbeb5e
noncomputable def c128trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x986fa64bfb6bbe992fedac00102f2612dd92fedacb764bf25500b770ad5402ddc2b55a6fa5e8025dbe19e009a6f867898400102f
noncomputable def c128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40107764090) c128trrl c128trrr
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1056599882) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40881220965) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0xa6f76fbe92dd00b000), (unpackWindows 6 2 6 0xaed86db6b261009000), c128t⟩
theorem c128tlll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlll.values = true := by
  decide +kernel
theorem c128tllr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tllr.values = true := by
  decide +kernel
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187715506772) c128tlll c128tllr (by decide +kernel) c128tlll_closed c128tllr_closed
theorem c128tlrl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlrl.values = true := by
  decide +kernel
theorem c128tlrr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlrr.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c128tlrl c128tlrr (by decide +kernel) c128tlrl_closed c128tlrr_closed
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143455410056) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trll.values = true := by
  decide +kernel
theorem c128trlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trlr.values = true := by
  decide +kernel
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144766145965) c128trll c128trlr (by decide +kernel) c128trll_closed c128trlr_closed
theorem c128trrl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trrl.values = true := by
  decide +kernel
theorem c128trrr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trrr.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40107764090) c128trrl c128trrr (by decide +kernel) c128trrl_closed c128trrr_closed
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1056599882) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40881220965) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 3887468557
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fb0323ff7ffd30c803d0cc40f1303003033c3cf003303fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 7727468557
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03c03d0ff4c32033033100c0cf030300f1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 9007468557
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf40f13f3033100f40cc3330ff000c0cf030303cc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf33f8ffef03fcf23fcbc320ff4c3233cbff2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 16687468557
noncomputable def c132tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x2e700779700031d644c000e759132bdc01d4340000000c0001400080c00000f40b001403e340
noncomputable def c132tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x2e7e75ca10b9f1d7284ae9c75ca127af5e6e7400bd7961b27ac7c6e74a6b1f1b9d29af5e6e74
noncomputable def c132tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 746346604) c132tlll c132tllr
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xae9c6e86b69af5c9da52e7c6e86b402f5c9b9d000e584cb402c779b9d9ebd7276940035b4b150000082c54000f8cb150003d014040171d6d90005e75b64000000c501000d64140400316132d
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187495707268) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x9e1d79d6ea7847c75baa611f1d6e802f1d67b62db007c5e802c03e78e00be759ed804c7c756200b0003c8ab7401f152dcd0001c0aba79ba1ad9eb1d477769ac751ddd9d70001c0804f5e7562
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xae9d79af5eba47c6bd72e7d79af5cb9c00173fa6be75a79abdc000d1f2e71f1af5e9af1d69e6adde75e72a7af1d69e6addc75e72a7ac01f7c6a6b007df18b6f1d79ca2dbe75e72a7af9d69e6
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178364773818) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49922417069) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xd79e75c751f100f007000), (unpackWindows 7 2 6 0xaf7a6b9ebae92e700b000), c132t⟩
theorem c132tlll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlll.values = true := by
  decide +kernel
theorem c132tllr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tllr.values = true := by
  decide +kernel
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 746346604) c132tlll c132tllr (by decide +kernel) c132tlll_closed c132tllr_closed
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187495707268) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178364773818) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49922417069) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 20527468557
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43cc3f3033130300cc00c0cf03fc0ccc
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffef0ffcff33c8ff20cf43fd30c8cfe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 23087468557
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fc03d0ff4c32033033100c0cf030300f1
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 159788557
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330c80ce03c4030303003d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 20527788557
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d0ff40f13f3033100f40cc3330ff000c0cf030303cc
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fe3ff80fe33c8ff233f8c3f
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 9007948557
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8f3d30f433d0ff433103c4ff000c0cf0303003d
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffef03fff2f3c8ff233f80cf
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 10371148557
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf4f0c00c0c0c03c4332
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 11651148557
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c830303c4030303003d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 18307148557
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c0c03c4c32
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 18947148557
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833d3cf7f3df3300f100c0c0c333003d
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3cbc3330fccff
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1037428557
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4c0c00c00f00fc0f0c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e0cf40c20038033
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 797428557
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40f1ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccc0ce003830e0f38cfd3ff4c3d3fc403d3cf40c2
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 4864788557
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f033080002003080033000f400f100fc4300c000c000f00c330033d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16704788557
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c00c03dc0f40f100c0c0cc3c4c02
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 18048788557
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2c0f40fdc3f40f1c3c4c0c00c0c30c0c403d
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00ff03f30fffc2300f3c2f3083c23f0bc03
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 18304788557
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c0c20f0bc0300f403103c400c00c0c3030300fd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 4097588557
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c300f400200c0c0c03c40c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 16897588557
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c03d00c0c0c03c4c02
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 772788557
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff3030c3c33f0c0030c0c00c0c303cc3c0c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc0fd03083c200f4c3d03c4cf13fc4f3d
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 775988557
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080ce03c4cf100c0c0cf03003d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 779188557
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f133c7c0c00c3c303030c31
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc00e33f400203080ce
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 788788557
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0cccc3d33c403d0308f0cfc30c0c00c0330f0300f1
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 791988557
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0cf333fcc3033c0c00c0cf03fc0f0c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0c20f080ce30f4f3d33c4ff100f43fd
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 795188557
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccc0ce0c080c20f38f3d33f403d33c4ff130f4ffd
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 798388557
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080ce03c4cf100c0c0cf03003d
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 804788557
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080fe03c4cf100c0c0cf03003d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 807988557
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03080fe03c4cf100c0c0cf03003d
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 820788557
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf030f0c00c03f03033f0c
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3d03080fe00f4c3d33c43f13fc433d
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 823988557
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303080fe30f43f100f433d03c7f0c3333c0c00c0c0c3c30cf1
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 827188557
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203f8f3d3fc403d30f40c2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 830388557
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7fcc03c4cf13c33f0c00c0c0cf033ccc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f83fe0cccffd30f4f3d33f40c2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 3457588557
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703dc3c43f1cfc433d
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccffc20ccf3330f0b3c2c308cc2f308fc2
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccff03c30ff3ccff3ffcf30f
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 4737588557
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03cc33f0cc33300f700200c0c0c03c40c2
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8577588557
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc03d00c0c0c03c40c2
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 17537588557
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333ccc3f00f7c0200c0c0c03c40c2
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 21377588557
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f030833333cc0f100f4f0c00c0c0c333033d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 222868557
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033803d00c0c0c03c4c3d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 542868557
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c80ce0f38ffd30f4f3d33f4032
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 798868557
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3d03c80ce03c4cf100c0c0cf03003d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 574868557
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d3fc403d30f4332
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 79028557
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fcf2c3c8cf2303803dc0f40f100c0c0cc3c40f2
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 431028557
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e03c4030303003d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1071028557
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3300f4fcc03c4f0c00c0c0c333033d
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2562388557
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd03c803dc0f40fdc0c40f100c0c3030330f1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfcfc8ff233cbcf20fcbff2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 4290388557
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40f100c0c0cc3c40f2
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 5186388557
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c00c03dc0f40f100c0c0cc3c40f2
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 5250388557
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f40fdc3f40f1c3c4c0c00c0c3000c403d
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03cc0ff03fff2000f3f2f3c83f23fcb003
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 5826388557
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf203f70fd03cb0f100f4c0c00c0c3003c703d
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fffc80330fcb3f23fcb033
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 18050388557
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd03c803dc0f40fdc0c40f100c0c3030330f1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3fcfc8ff233cbcf20fcbff2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 18306388557
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0303c4030303003d
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 18946388557
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf300f4fcc03c4f0c00c0c0c333033d
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 233588557
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d00c0c0c03c4c3d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 799988557
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7fcc03c4cf13c33f0c00c0c0cf033ccc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303383ce0cccffd30f4f3d33f40f2
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 838388557
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc30c70cc30300cc0f30ff0ffc0cf000c3c30f3c300c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30fc8cce0f383fd3ff403d3cc40f133f40f2
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 870388557
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe03c403d00c0c0cf030c3d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 873588557
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f803d00c0c0c03c7c3d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 3459188557
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403d00c0c0c03c703d
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff203c8cf20fc83f3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part147
