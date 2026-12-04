import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c0M : Machine 4 := unpackMachine4 4567143207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c00ce003080cc2000cc0331000f400310000030000c0c40002
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 4595943207
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x8033103cc4003d00f000031000003000003003031
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0003c030f03c3c00fe0330803c2000f80033
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 4599143207
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x83f100f4c310000c0000c40f1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fe0f0803e03f8033
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 4602343207
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0fe0f0803e00cc03d00080310000c0030c40c2
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 4544775207
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030f003080cc2000cc0331000f400c0000003000000c40002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 4547983207
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 4551183207
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 4554383207
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 4557583207
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 4563983207
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4567183207
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 4570383207
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 4573583207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0800e00cc03d00080310000c0003c40c2
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 4579983207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 4583183207
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff403d30f40fd30c40f10000c0000c43f1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00f80fe00080c20f083fe
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4586383207
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c2330bc02c0f400230080c2
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f803ecf08fc2ff0bc3e
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033f0333ffbffe00cc00f
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 4589583207
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc70f133c43f100c70310000c00f0000f1
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2000b00203080fd00f703d30f70fd
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0fe0ffb3fe00fb03e0f0b3c23f080fe
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 4595983207
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c000f00c3c003e0330803c2000cc0002003c4003d000c400000c00000c000cc400c2
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 4599183207
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 4602383207
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 4544799247
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4002f0300310000c003033031
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33cfcf3003c0f3330bcc200cf0f3
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 4544799267
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00803dc0f4002f0300310000c003033031
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00f00cc0f3c308cc2f30b0f3
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 4544799287
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4002f0300310000c003033031
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00fc0cc0f3330bcc200cf0f3
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 4544799467
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030803dc0f4002f0f00310000c0030f3031
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00fc0cc0f3330bcc200cf0f3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 4611847527
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c00ce003080cc2000cc303100cc4003c0000000c0000c40002
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 4611847547
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce0f0800e00cc0f10008031000003c30c40c2
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 4615175207
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c00ce003080cc2000cc0331000f400310000000c00c0c40002
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 4627855207
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a0a9ea8c00680a7aa3005a029ea8c00682a7aa30665c00014a006800baa30000000004019970000100665c000142016800baa30
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cc800274d002c5d53b040034f54ec1002d3d53b060cc800a9b900000008a060cc80007158332000a6e40031754ec1
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251770823297) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3418014f5981680a7a65205a0a9e99480006a9db5a3418001749ad060005d2600000114c08068000060a0001aa76c6816800ba652
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb4f54877b418014f3aed060153ceb002c5d521dc00300028173418054f59ad060153d663418000120ed060005ceb
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093987409254) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253918349133) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9e853d00ba9ea85d500a98053001400140010000), (unpackWindows 8 3 5 0x8332005816800d0b41868300030000), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251770823297) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093987409254) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253918349133) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 4627863207
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c733130c43313cc4f0000c43000003000cc03031
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdcc34f0dc33700d3034ff10fc73f1003430d
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec33800ecf08fc20c3b0c233083023f3400203083c2
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33c3f3003c333cf3803303cf00f
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 4627871207
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3133c4031c0c4c310c0330000030003000f00
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08002c0083023c34ccd003700d3034fcd
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce0f3830ecc380cecf0800ec308cc20f0b00e
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c30fcc3c0cf0fcc00f00cc33303cf00f
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 4627879207
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc703130c4f31cc00f0000030000c00031
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308302030b0c23334fcdc034c0d3c34002
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303cc033c0cc333c3383ce003830e033b3ce
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30f0fcf3f3003f30f
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 4627935207
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc5d53b0400b1754ec100000008a060cc80007958332000a6f406800baa3005a002ea8c19998000508000000004019978000100666600014a20c48000281
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d060005ceb002c5d521dc0006a9db5a3418000120c00300028173418001749ad060005d2600000114c08068000060a0001aa76c6816800ba652
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253918349773) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xba2ea800140010000), (unpackWindows 8 3 5 0x8332005816800d0b41868300030000), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253918349773) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 4627951207
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x285c4b6e557680003028aae5c4a2d62ab800069572ae5c4a2d40031712db900000008a05a64800028172920000a0406700b89280000000040157680b8918051c02e24a1cab8000695
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc540016f8c00a171276f000c0009c5eed300004833394000120e8e50005be355e202e152a8e50005c26051c02e152aed30005c26019c0001428000625ba1a33940017098000625ba52
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb82e2400140010000), (unpackWindows 13 3 5 0x455772ae0051578828e019cabb6f1551ca339576980030000), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 4631047207
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00c3c0cc200338003300cc400020000000310c0c400c2
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 4634255207
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f03080ce00ccc0d0008031000300030c4302
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 4634335207
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f03080ce00ccc3d00080310003c0030c4302
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 4659847207
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc200cc40f310000800310000000c000f003031
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c030f03c3c003300f08003e003f8000f
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 1 3 2 0x0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 4663047207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0ff803e03f803303083f10008c31000003103c43c2
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 4666247207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e03f803300080c2000003130c43c2
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 4864647207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc2000cc000f00cc400020000000c0000c400c2
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 4931847207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f00080c2000003103c43c2
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 4935047207
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f00080c2000003103c43c2
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 4963855207
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 4963863207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 4963871207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 4963879207
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 4963895207
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4963903207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 4963911207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 4963919207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc00d00080310000c0003c40c2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 4963935207
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 4963959207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3002030b0fdc0f40fd00080f1c3c40310000c00c0c403d
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf003f00f303c03e00cf3c233083c23f08c33
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 4963975207
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c000f00c3c003e0330803c2000cc0002003c4003d000c400000c00000c000cc400c2
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 4963983207
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 4963991207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803e00cc03d00080310000c0003c40c2
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 4967055207
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf03f83c200f803300080f13034031000300030c40c2
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 4967135207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf03f83c200f803300080f130f40310003c0030c40c2
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 4973495207
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc400dc3c4c3103c43f100c73003c00c0000030000c03031
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b0c2cc080c23308002c0083cd03370cdcf34302
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccf30ccc03330ccf330ff80fec3f833e00fb03eccfb3fe
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 4973575207
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c70f1ccc70310cc4f313f003c0cf030c000000c03300031
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33083c20308302cc0b0c200083fdcff40fd0cf733dc3f7002
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f330cf3fe00cc333c3fb33e03fb03e3f0803e0cf83fe
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00f0fccff3c03cf0f
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 5843943207
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc003c003f000c30003000000030000f0003300
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c433310fcc40c310ff0000310c0c43c31
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380f3d003080c3d0cfc43ff1000f4033d
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c0f330003c0c3300f380fce000cc0333
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 5879143207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0330f080fe003c3f100f40310000c0030c40c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 5882343207
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c203f803330c403d0000c0000c40c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 5824775287
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc300031cc0333cc00c030330c0330030c0cc3033000000003000003003cc0
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f033cc00f3303ccccf3000cc00c203308033d000f4c03d30cf4c033
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 5824775427
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f0cc0f300c3c3c03f000000c00f0000c0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c0330ccc0f30cf4f3d0cc403d30f40c2
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 5824775487
noncomputable def c64tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30030c0cc303f000000003000cc00000c0
noncomputable def c64tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f0303ccc0f0fcc0033003cc0cf303fcc0
noncomputable def c64tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c64tlll c64tllr
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf4003100cc4fcfc0f3f33cfcff3f0ccfcfc3f00cfccc3f3333cfccf030fc3c3f3ccfc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c64tll c64tlr
noncomputable def c64trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf7c33d0ccf4033df00f4f03dfc0f4c33d
noncomputable def c64trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf033fc0cc0033fccf400c20330bc033
noncomputable def c64trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c64trll c64trlr
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3c030f3c03ff00f0cc3ffcf3f33ccfcf3033cfc0f33c3cff0f3333cc000f
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c64t⟩
theorem c64tlll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlll.values = true := by
  decide +kernel
theorem c64tllr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tllr.values = true := by
  decide +kernel
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c64tlll c64tllr (by decide +kernel) c64tlll_closed c64tllr_closed
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trll.values = true := by
  decide +kernel
theorem c64trlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trlr.values = true := by
  decide +kernel
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c64trll c64trlr (by decide +kernel) c64trll_closed c64trlr_closed
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 5824783207
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c403d0000c0000c40c2
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 5891847547
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2033803330c40f1000003c00c40c2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 5907847207
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10ccc43f310c3c43031030c40f00000000300000c43c31
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c0c3300ccc0f3300f380fce0030800ce033380033
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 5911055207
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c00330330800ce003cc03310c034003100000c0000c0c400c2
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 5911135207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c00330330800ce003cc03310c0f4003100000f0000c0c400c2
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 5914255207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0c2033803330c4c0d000300000c4302
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 5914335207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0c2033803330c4c3d0003c0000c4302
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 5939863207
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f10cc73313cc4031c0c73c000003c03f00c31
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdcc34f0d033700d3034ff10fc73f1003430d
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3fe3f080fec3f8cc20f080c2cf34fcdc30b3c2
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0ccc0f30fcc30f
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 5939871207
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc703130c4331cf00fc00000cc00f00031
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08ccd3f370020c3730d33c4ff13034f0d
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fecf0b03ec308cc20f0b33e
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c3f30f033c00f0ccc0f30fcf00f
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 5939879207
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c310cc73313f0003100003c0cf03031
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23334fcd030b30d3fc4c0d0c34f0d
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3cff803303fb0fe0ffb033
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fcfcc00fc03f30f
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 5939959207
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdfc3f4ff3d03cc43f3dffcf400310c0c4f3c00000003c0fcf033031
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03c0f0ffcfcc000f3c03fc03300fcfc0fe0330800fe000ccf3f3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3f00), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 5943047207
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0fe00cc00f0fc40c2000003130c43c2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 5946247207
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f8033003c0c2000003130c43c2
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 10963943207
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c403130c4f313c00cc00000c000c00fc0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080ce00f433d00083ce
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 10967143207
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c310cc4f313300fc00000c003c00031
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080ce00f433d00083ce
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 10995943207
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3133c403130c433133003c00000c003c00fc0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080fe00f433d00083fe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10944775207
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ccc00f030833d00080330cc4cc000c4f000000c00030003d
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 10944783267
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1c00c400f1c03c7300c0000030000c0300031
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0b030230c08c002c00f40002c00080302
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0833c2ccf0803c20030b00c23030b03c2
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c00cfc033c000f003cf00f3303cf000f
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 10944783427
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf03cc3c200cc3f30c0bffd00083fd33f7cfd3ff40c2
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 10944799247
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008031c0c4c0c0000c00f03003d
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f0f333cfcf300cf033c308cc2f3080f3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 10944799267
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008031c0c4c0c0000c00f03003d
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f0f333cfcf300cf033c308cc2f3080f3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 10944799287
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008031c0c4c0c0000c00f03003d
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f0f333cfcf300cf033c308cc2f3080f3
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 10944799427
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc30203080f330f403100f7c000000c0030f0002
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 10944799467
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008031c0c4c3c0000c00f0f003d
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f0f333cfcf300cf033c308cc2f3080f3
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 11011847527
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc00c4c3100f033c00000c00f000fc
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080ce33c4ff100083ce
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 11015175207
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3133c4ff100c4c3100000c00f00331
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080ce03f43fd00083ce
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 11027847207
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ccc00f0f380c203380333fc4f3133c4031000030030c4002
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 11031047207
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ccc00f0f380c203380333fc4f3133c4c3100000310cc4002
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 11034255207
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f03080ce00ccc0d0008031000300030c4302
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 11034335207
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f03080ce00ccc3d00080310003c0030c4302
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 11043847527
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc43fc3ff00313cf00fc00003c030f0cfc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0330ccc00f03080fe33c4ff100083fe
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 11059847207
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c333003c3fe03080fe00ccff13cc4cf130c40000f000310cc4002
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 11066255207
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3c203f80f30c08c0d0008031000300030c40c2
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 11066335207
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3c203f80f30c08c3d00080310003c0030c40c2
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 12224799267
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2fcf7002cc0833dccf4c3d00f703df0f4f3d
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf33ccff3303cfc330ccf033f30803330cf333
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc3c0cfc33c30fcc3cc0f003f00ff03cf0f
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 12224799467
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2fcf7c02fc0833dccf4c3d00f703df0f4f3d
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf33ccff3303cfc330ccf033f30803330cf333
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc3c0cfc33c30fcc3cc0f003f00ff03cf0f
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 12314255207
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0c2033803330c4c0d000300000c4302
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 12314335207
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0c2033803330c4c3d0003c0000c4302
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 14867871207
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38c4800028100000008a04168d27a55005b949ea8c016880ba55071920000a0416e00baa30665d49ea8c199700baa1800000000400068800050801b802ea8c006e527aa30
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38cccf5474d000c5d527c78cc975474d002d3d2b915ccc975474d73333d51d378cccf549b9000c002b9178cc97549b9e3320001c55ccc97549b973333d526e400b174ae45
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1979040401173) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x199700ba652665d49e994816e00ba62ab718001749806e000062a05b949e98a80006a93b1acb8c00174999970000302000d3d527c400b4f549f100000114c08dc60005d26
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb99aa4f3aedc66a93ceb002d3d5233f2e60005cebb71800173acdc60000483000c000a25edc66a93d66cb99aa4f598dc66a93d66cb8c000120c00b17548cf
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111754074) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977253873) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa4f402ea7aa1754d52600140010000), (unpackWindows 12 3 5 0x5b803738ccb999002cccbadc61b8ccb9997180030000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1979040401173) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111754074) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977253873) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 14871071207
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f000cc003f0330800020030800ce00034303100cc430c0000003000000c4030d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 14874271207
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c0b00d3034002c0c4c310000c0000c400d
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc03303cf0f333080ce3c080c2c30b0ce
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 14909471207
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c20008ccdf337002c034c3100340310000c00c0c7c0d
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcff30fcf3f3ffcc03333cc0fef30b03ec3fbcf3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 15104671207
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f03308000200308003300034003100cc400c00000030000c300030d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 15168671247
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f1003700d00c70310000c0030300f1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08033
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 15168671267
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0f1003700d00c70310000c0030300f1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08033
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 15168671427
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034002c3c400dc034031c0c7c000000c0030f00f1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03300ff03f0f0b3c2030b0c23308fc2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 14867879207
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf10fcc430f10f0c43031030c433310fc00330003c003c0000000300000c000031
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f00ccc0033030cc0f3300f3800ce033380c0d0ffc4000d003080fce
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 14871079207
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330dcc034030d000343331cccc4300dcc0c400310c0c430c00000030000f3000331
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f033cc00f3303ccccf3000cc0cce3333800ce003080cc230338c033
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 14874279207
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b00d3034302c0c4c310000c0000c400d
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03fc338033c308cc2033b033
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14899879207
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300310c0c433c0ccf00003100f0303c0000003000cc000c3c0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340f0dc3c34cf0d00037000dc3cc4cf310fcc4c00d
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f83cc2003fb00fe0330b0cc20030b00c230308ccc2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfcc03f03cff0f3fc0fcc003f000cf003300fcf003f
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 14909479207
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b00d3337ccdc0c4c310000c0000c400d
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03f00cc3f3f3080fec3fb3f3
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 15104679207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310f00fc000c40c00000c003c00cc0
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f300fc3330c340c200cc0f3
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15168679247
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f1003700d00c70310000c0030300f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233083c2cf08033
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 15168679267
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f1003700d00c70310000c0030300f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffcf08fc2c308cc20f08033
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15168679487
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd030b0f1003700d00c70310000c0030f00f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f0803333083c2cf0bc33
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 14867911207
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c403130c4f313c00cc00000c000c00fc0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f03080ce003430d00083ce
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 14871111207
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c310cc4f313300fc00000c003c00031
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f03080ce003430d00083ce
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 14899911207
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3133c403130c433133003c00000c003c00fc0
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f03080fe003430d00083fe
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 15104711207
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f030830d00080330cc4cc000c4f000000c00030000d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 15168711267
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2003c4c0f100037300c0000030000c0300031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffc00cc003f003ff33c20030803c20cf080033
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 14867919207
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f030800d0c340ce30c4cc000c43000000c003c00f31
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 14871119207
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f00cc03f030800d0c340ce0cc403130c4f000000c003300f31
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 14899919207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fc000c4cc00000c003c003c0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc0c23cc400d0c340fe
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15104719207
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0c2003430d00cccc000c4f000000c000300331
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 15168719247
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310cc33330c000c4300c000003000cc003300c
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd30334000d303c40cf1333c4c00d
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033ccf0800330c0cc03c20030830c2cc30833c2
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc03f0cccf3333000fc00ff
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 15168719267
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc002003c4c0f100037300c0000030000c0300031
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc003f003fc003300f0833c2ccf0b0033
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 15168719427
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc3c230340c200cc03103c7c000000c0030f000d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 15168719487
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c340f10034c0d3ff3ffcfcf0cfcf3f0031
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3cc3c200cfc333f37fcdfc34ccdf3340c2
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0fff3fc3ff0cfcf3f00fcc3ff0fff3f
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 15114343207
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0c0c403310c3c430c0000003000003000031
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00f380033000fc000e0000800c20330800ce
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 14099943207
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313f0003130c4f000000c000c00cc0
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3ce00fc0c23fc403d0cf40ce
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 14103143207
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc4cc00000c003c00fc0
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3ce00fc0c23fc403d0cf40ce
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 14234343207
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380c330c403d0000c0000c4302
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 14298343207
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0ce030800e000c03d00080310000c0030c4302
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 14362343207
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380c330c403d0000c0000c4302
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 14490343207
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c403130c4f313c00cc00000c000c00fc0
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c30f0c03f03080ce00f433d0c083ce
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 14554343207
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c310cc4f313300fc00000c003c00031
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c30f0c03f03080ce00f433d0c083ce
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 14938343207
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c08c02000b0020c08c3100f40310000c00c0c703d
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0f300cf033c3ccc0e033800ec308cc2c03b0ce
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 15002343207
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2dd484200000114c08000016e81a9ce6000aed41098002bb584e6000aed40030008bb59cee0001624000000228184ee00016267368000100000000004021368000100019a000102006b80005a1
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ce6ea529380085294a4e0426ea5293a739add4a4e0020ea5293a139ba94a4e0426b75293a739816ea4e0020b752938109816ea4e00014a52108008016ea4e84e605ba93a139add4a4e
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61425730) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8016e9d384e6002e6ee739800b9bb0020002e6ee13980006af9ce60001abc109800b9bb000c0009a5e139800b75e9ce6002dd78003000b75e84e74a5293a739d294a4e0426002dd7810980006af
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84e74a5274e739d2949d300214a5274e139ba949d39ce6ea5274c109d2949d30020ea5274e139add49d39ce6b75274c0082dd49d384e605ba74e739816e9d30426b75274c109ba949d3
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71271115219) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71356205646) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a51d4a2dd402dc002c0010000), (unpackWindows 6 3 5 0x2739c273042600400030000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61425730) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71271115219) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71356205646) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c143M : Machine 4 := unpackMachine4 15130343207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3133c403130c433133003c00000c003c00fc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f03080ce00f433d0c083ce
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 14173543207
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4fc000c4c310300cc00000c003c003c0
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce0c0c03f0cf40c233c4ff100f40ce
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14301543207
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce0c0cc310000c0000c403d
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14365543207
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14493543207
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc0ce00f433d03083ce
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 14557543207
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc0ce00f433d03083ce
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 14941543207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c200f703d030b0310000c0000c4c31
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ccff3300fc333f3080cec33b333
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 15133543207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c43310300cc00000c003c00fc0
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f3833300fc0c23fc403d0cf40ce
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 15261543207
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c4c313cc4cc00000c003c00fc0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc0ce00f433d03083ce
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 15146343207
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df3c403d0cf403130c4cc00000c00f300cf1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc3fe3ffbffe03f8cfe0308c3ef0fbcfe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 15210343207
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2f3c403df008c310000c0000c4cf1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffbffec0cfcfef0f80fe33f83fe
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 14131943207
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f0003130c4cc00000c003c003c0
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03f83fe00fc33d33c4ff100f40c2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14135143267
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff10c3c403f10cfc43fcc000c430cc0000030000cf303031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03ff8cffe000fcc0fe00ff8c03e003080fc2003f8c3fe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14135143287
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d2e00016240000171999019edcb6991f47b72da6400000008a05f47800ba44019eb8b6990067800040800000000401f478000100019e002e911f47ae2da64
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67e5b96d17d1f96e5b45f4781716d1019f16e5b45f47c5b96d1a3e8000aef40030008bbd000196e666406b80005a133e8000aef406781716d1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73111961) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcfa000b8dea3e8002e378cfa372dcbea3e8dcb72f8003000b8de33e8b8b72fa8fa2e2dcbe0000b8ccc080003733302000cb8b72f8003372dcbe
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x345b97cf000d96e5f3ccfa65b97b7a3e996e5edc00301717cfa3e805c5edccfa45b97b733e80001ebe8fa00007af33e805c5ede8fa45b97b7
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316503) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7316e40b8b72d5c5a002c0010000), (unpackWindows 6 3 5 0x28fa19f47d1e033c0030000), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73111961) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316503) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14135143467
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd000f4f03dfc0f43031fc0c430fc000003000000c403f1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ffc00fe3c3fbf0fe003080fc20cff4f3fdfcff4f03e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14135143487
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f4f0fd00fc4003d3c0f400310c0c7f0000000030000c3f3f031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f00ffcf0fefc3f8003f003080fc20cff4f3fdfcff400fe
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14525543207
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313f0003130c4f000000c000c00cc0
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83c300fc0c23fc403d0cf40fe
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14589543207
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc4cc00000c003c00fc0
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83c300fc0c23fc403d0cf40fe
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15165543207
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc403130c433133003c00000c003c00fc0
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff83f300fc0c23fc403d0cf40fe
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14144751207
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c00c03dc0f40310000c00c0c4c02
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14464751207
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14547951207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f4c313cc703d00c4f0033003000000c00cc03031
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0f0c3c0fc0cec33b0c23c080c2330b003
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14551151207
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d00f73313cc703d30c4031c0c4f000000c003300331
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0f0c3c0fc0cec33b0c23c080c2330b003
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14554351207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc020cf733d00f73313cc703d30c4031c0c4f000000c003300331
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fc30f303030c03fc338cc203380c2cc08f02c30b003
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14557551207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f020cf403dc0f733d30c4031c0c4f000000c003300f31
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f3c0f0c3c0ff0030c0c0cec308cc2c33b303
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 14867951207
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3d0f0f40c3d000f7303d330f4f300000c43300000003000ccc033031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f3000ffc033f0338c033303ccf3020030833020c008f002ccc08c0ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 14871151207
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf4c03d00cf7333100cc43331000f400310f3033cc00c30000000c0033000cc3033031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fc033f300cc0cce33338003fcf3080cc20f30830c2cc00800c2cc308c0ce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 14874351207
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b30230f4c02f008c3100f40310000c00c0c703d
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc0cc0f3c3cfcc2033b0c2fc080c2330b0ce
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15104751207
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ff0c230080c2330833d00f703d00c40003000cc0c0c733d
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 15175151207
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f703d03f70310000c0000c4cf1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fc3cec308cc2303b3ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 15187951207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf40c3d0c3c43cf10ffc43f00000c43c0000000300003c000c31
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc0fce300cc00c20f0083f0200f38cc33
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 15207151207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403df0f4cfdf0c4cf10000c0000c7cf1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffefffb03333fbcfef0080c2f0f83fe
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 15210351207
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00803d3008cf10000c0000c7cf1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffec0cc3fef0f8cfef3f8ffe
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 15296751227
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c403dc0f4ccc0000c00c030031
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 15296751247
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803dc0f40310000c003333031
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf3c308cc2c0cc03f
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 15296751327
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0fc00030c03c303c00000003000030003300
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0830020f008003d0cf303fcc000c40c3d
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f30c3ccc33300308c033330cccf33
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0c3f00ffc3ff330fcc33f333fcc003f
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 15296751447
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300803df0f7cfc0000c0033f0031
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3030b03333cc03f
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15296751527
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3133ff33ffc30ff330fc00ff333fc303f03fc0cc0f033c000000300003f0030fc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff00ffcc3ff03cfc30f3000fcc0ff0ff080cc20cf083002000f40f3d00308c033
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14163959207
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc430310cc00c0c0333003c0000c00300000000c00033000c300
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0c00c3c030cc0c00c200338003d0f0c43331030f40cce
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 14464759467
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 14464759547
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c403c0000c00f000c3c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc0303f40c20f0bc03
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 14643959207
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40c00000c003c00cc0
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc03030803e0cf8f03
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 14871159207
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf7c310000c0000c403d
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3f3ccc330308ccef33bc33
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 14874359207
noncomputable def c186tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x600008dbd6ddb701710ac10000000002281bb6ed00002dbd04aed00002dbd000cf0000040801b6b0000028100000000001006ddaf0000010095daf00000100bb76b00000281
noncomputable def c186tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257ae218ac16ddb7016b8ac10025786218ac16ddb7ae218ac195db7ae218ac100257c4218ac16ddb786218ac10025701710ac16ddb7c4218ac195db7c4218ac195db786218ac1
noncomputable def c186tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315374979777) c186tllll c186tlllr
noncomputable def c186tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257ae2b8ac16ddb7000056d500257862b8ac16ddb7ae2b8ac195db7ae2b8ac100257c42b8ac16ddb7862b8ac100257016b8ac16ddb7c42b8ac195db7c42b8ac195db7862b8ac1
noncomputable def c186tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257862186d56ddb7ae2186d500257c42186d56ddb7862186d595db7862186d500257017106d56ddb7c42186d500257000056d56ddb7017106d595db7017106d595db7c42186d5
noncomputable def c186tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315350816469) c186tllrl c186tllrr
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636315374619329) c186tlll c186tllr
noncomputable def c186tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x257862b86d56ddb7ae2b86d500257c42b86d56ddb7862b86d595db7862b86d500257016b86d56ddb7c42b86d500257ae2186d56ddb7016b86d595db7016b86d595db7c42b86d5
noncomputable def c186tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb70171083695db701710836000db00005c2e6ddbb00005c2e95dbb00005c2e0025700005ae1000000004530200257ae2b86d56ddb700005ae195db700005ae1000000171091a
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636318272882389) c186tlrll c186tlrlr
noncomputable def c186tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb7016b883695db7016b88366ddb7ae21883695db7ae21883600257ae2188366ddb78621883695db7862188366ddb7c421883695db7c421883600257c42188360025786218836
noncomputable def c186tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xc421894a000008621894a6ddb7ae2b883695db7ae2b883600257ae2b88366ddb7862b883695db7862b88366ddb7c42b883695db7c42b883600257c42b883600257862b8836
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2572709234742) c186tlrrl c186tlrrr
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2572709595190) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636318272227029) c186tll c186tlr
noncomputable def c186trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1284310c5ebb6edc4310c5e000122e210c5ebb6ed84310c5e04aed84310c5e00000ae2b894abb6ed2e210c5e00000016b894a00000c42b894a00000862b894a04aed2e210c5e
noncomputable def c186trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x12c5710c5ebb6ed000b5c5e0001285710c5ebb6edc5710c5e04aedc5710c5e000122d710c5ebb6ed85710c5e00012c4310c5ebb6ed2d710c5e04aed2d710c5e04aed85710c5e
noncomputable def c186trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385059253342) c186trlll c186trllr
noncomputable def c186trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x12c4315c5ebb6ed2d715c5e0001284315c5ebb6edc4315c5e04aedc4315c5e000122e215c5ebb6ed84315c5e00012000b5c5ebb6ed2e215c5e04aed2e215c5e04aed84315c5e
noncomputable def c186trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4aed000b886e6ddbb0000058b00012c5715c5e00006000b886ebb6ed000b886e0001285715c5ebb6edc5715c5e000122d715c5ebb6ed85715c5e04aed85715c5e04aedc5715c5e
noncomputable def c186trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82382530108510) c186trlrl c186trlrr
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82381768449118) c186trll c186trlr
noncomputable def c186trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x122e210be3bb6ed84310be300012000b8bc3bb6ed2e210be304aed2e210be3000db000005a3bb6ed000b8bc3bb6ed0000079704aed00000797000060000279704aed000b8bc3
noncomputable def c186trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1285710be3bb6edc5710be3000122d710be3bb6ed85710be304aed85710be300012c4310be3bb6ed2d710be30001284310be3bb6edc4310be304aedc4310be304aed2d710be3
noncomputable def c186trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82383985511395) c186trrll c186trrlr
noncomputable def c186trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1284315be3bb6edc4315be3000122e215be3bb6ed84315be304aed84315be300012000b5be3bb6ed2e215be300012c5710be3bb6ed000b5be304aed000b5be304aed2e215be3
noncomputable def c186trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x12c5715be30001285715be3bb6edc5715be304aedc5715be3000122d715be3bb6ed85715be300012c4315be3bb6ed2d715be304aed2d715be304aed85715be3
noncomputable def c186trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385059273699) c186trrrl c186trrrr
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 82385080224739) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2636332530664843) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2921433418) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 5 0xae2b8862b8c42b8016b8ae21886218c4218000b8c5715857152d715c4315843152e215000b5c5710857102d710c431084310017102e210000050000200000), (unpackWindows 11 4 5 0x95dbb6ddbb000db0025795db76ddb70001204aedbb6ed0000600000), c186t⟩
theorem c186tllll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllll.values = true := by
  decide +kernel
theorem c186tlllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlllr.values = true := by
  decide +kernel
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315374979777) c186tllll c186tlllr (by decide +kernel) c186tllll_closed c186tlllr_closed
theorem c186tllrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllrl.values = true := by
  decide +kernel
theorem c186tllrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllrr.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315350816469) c186tllrl c186tllrr (by decide +kernel) c186tllrl_closed c186tllrr_closed
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636315374619329) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrll.values = true := by
  decide +kernel
theorem c186tlrlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrlr.values = true := by
  decide +kernel
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636318272882389) c186tlrll c186tlrlr (by decide +kernel) c186tlrll_closed c186tlrlr_closed
theorem c186tlrrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrrl.values = true := by
  decide +kernel
theorem c186tlrrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrrr.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2572709234742) c186tlrrl c186tlrrr (by decide +kernel) c186tlrrl_closed c186tlrrr_closed
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2572709595190) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636318272227029) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trlll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlll.values = true := by
  decide +kernel
theorem c186trllr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trllr.values = true := by
  decide +kernel
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385059253342) c186trlll c186trllr (by decide +kernel) c186trlll_closed c186trllr_closed
theorem c186trlrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlrl.values = true := by
  decide +kernel
theorem c186trlrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlrr.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82382530108510) c186trlrl c186trlrr (by decide +kernel) c186trlrl_closed c186trlrr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82381768449118) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrll_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrll.values = true := by
  decide +kernel
theorem c186trrlr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrlr.values = true := by
  decide +kernel
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82383985511395) c186trrll c186trrlr (by decide +kernel) c186trrll_closed c186trrlr_closed
theorem c186trrrl_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrrl.values = true := by
  decide +kernel
theorem c186trrrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrrr.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385059273699) c186trrrl c186trrrr (by decide +kernel) c186trrrl_closed c186trrrr_closed
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 82385080224739) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 3) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2636332530664843) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 3) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2921433418) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 14877559207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf403df0f433df3000310000c003303c31
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3ff0cccf3333bcce30cfcf3
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 15104759367
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33100f40cc0f3003133003c00000c003c00fc0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3f33fcc03f3ccc0f30c080c230cccf3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 15104759547
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0000c00f003c3c
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f403dfff00310fc4c3d
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c189tll c189tlr
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f30cfc3303083fd3ff7ffd0f08c3f
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 15251959207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f0003100f4f000000c000c00cc0
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 15255159207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f4cc00000c003c00fc0
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 15261559207
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200c403d0cf4cc00000c003c00fc0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330f38c330ccccf3
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15283959207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f000310cc4cc00000c003c003c0
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303080fe0ff8f33
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14080775207
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f00f433d0308cc000c4f000000c000300331
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 14144783267
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0003
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 14208783267
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 14272783267
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000800c2c00f4c0f1000f40002003c40031c00c4300c000003000cc03300f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003fc000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 14336783267
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003fc000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14592783267
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff0030803c2c000c00f1000f4300c000003000000c4c002
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 14656783267
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff3000c03c2c000c30033000800f1000f4300c000003000000c400c2
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 14784783267
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0033
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14912783267
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b3002c00f4c0f1000f4c002003c40031c00c4300c000003000cc03300f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc00fcc033000fc00ffccf08c3c20cf0803c2c0308c0c2c0f0b0033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14976783267
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30b00c2c00f4c0f1000f4c002003c40031c00c4300c000003000cc03300f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc00fff033000fc00ff0c0cf33c2c00ccc3c200f0b03c20cf08f033
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30ccc00), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 15168783267
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400f1303c7300c0000030000c0300031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc003f003ff33c20030803c20cf0b0033
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 15232783267
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00200308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f0b0033
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14208783287
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f400c2c03c4c0f1000f40031c00c4300c000003000cc03000f1
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc33c2ccf0b03c23030803c230f08c003
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14272783287
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000800c2c00f4c0f1000f40002003c40031c00c4300c000003000cc03300f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003f3000c003f003fc33c2ccf0b03c23030803c230f080003
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14336783287
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2c0308003dc03c4c0f1c00f40031c00c4300c000003000cc03000f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff003f3000c003f003ff33c20000cc3c200f0b03c20cf0b0003
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14464783287
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0b00300c40f10000c00303003d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 14592783287
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03083c2c00c0f100f4c0c0000c0000c4c02
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14656783287
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f0b003300c0f100f4c0c0000c0000c40c2
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 14912783287
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff0030803c2300cc00f1000f4300c000003000000c73002
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c213M : Machine 4 := unpackMachine4 14976783287
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff3c0ccc033cc0cff0330030800f1000f4300c000003000000c403c2
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15104783287
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4003d0fc300031003c43fc00c03030c00000030000cf00330c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fcc3f333fcc003f300ccc0f303cf400c200f08ccf3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 14080783427
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03083c200fc3fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 14109583447
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc7cf10fc7f3100c7c3103c4cfc30f0f3c33000003000f003f00ffc
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fcfce0f08cce00ffffd0ff4ffd33f7c3d0cf7f3df3f40c2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 14141583447
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3df0f7c3103c43f133f0ffc0000c0030f0031
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe00fc0fffff40c2f3f43fd3ff43c2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14208783467
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4f002c03c7c0f1000f40031c00c4303c000003000cc0f000f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ffc0ff000ff003f003ffc3c23cf0803c2c030bc0c2c0f0bc003
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14272783467
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0008f002c00f7c0f1000f40002003c40031c00c4303c000003000cc0f300f1
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff003ff000c003f003ffc3c23cf0803c2c030bc0c2c0f080003
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14336783467
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00200308003dc03c7c0f1c00f40031c00c4303c000003000cc0f000f1
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff003ff000c003f003fcf3c20000f03c2f030803c2f0f0b0003
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 14592783467
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc3c2f0080c2c00c0f100f4c3c0000c0000c4c02
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 14912783467
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff300cc00c200f0bc033cc00800f1000f4303c000003000000c4f002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 14976783467
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc0cc003fcc0cc03c2f00ccf0333c00800f1000f4303c000003000000c400c2
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 14272783487
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000800c2c00f7c0f1000f40002003c40031c00c4303c000003000cc0f300f1
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff003f3c00c003f003fcf3c20000f03c2f030803c2f0f0b0003
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14336783487
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2c0308003dc03c7c0f1c00f40031c00c4303c000003000cc0f000f1
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ff003f3c00c003f003fc0003c000fc3c200f0b03c23cf0bc003
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 14464783487
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0bc0300c40f10000c0030f003d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 14528783487
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc03ff0ffcff0f0bffd03083fd33f7cfd3ff7c03
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 14656783487
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fc03f30fc0ff0f0bffd03083fd33f7cfd3ff7c03
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 14784783487
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc03ff0ffcff0f0bffd03083fd33f7cfd3ff7c33
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 14912783487
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3c0cc003f300cc00c200f0bc033cc00800f1000f4303c000003000000c7f002
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 14976783487
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc0c20f0bc3300c40f10000c0030f003d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 15104783487
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc03ff0ffcff0f0bffd03083fd33f7cfd3ff7c33
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15168783487
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d03c7ffc00c43f1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff03fc03ff0ffcff0f0bffd03083fd33f7cfd3ff7c33
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 15296783487
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff00fc3c2f0cc0ff00f403103c4c3c0000c00f0f00c2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 14144799467
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c403dc0f703c0000c0000f0031
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c3c308cc2c00f0c3
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 14323999207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00f833d030833e0cc4cc000c4f000000c00030003d
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 14464799207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0cf40c2030ccc000c43000000c003c0003d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 14528799207
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0cf40c2030c0310cc4f000000c00330003d
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 14919199207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c0f40c2c30b0310000c0000c403d
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 14976799327
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc0f330f40c200fcc0c00c7c000000c00003003d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 14976799527
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c03f3fc00f00fc030f3f003303c000000c003c03cc0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00fcc3f0cfcf3d0308c3d0cc403d0cf40f3
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 15104799207
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030803d0cf40f300c43c03f00f000000c003300331
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 15168799227
noncomputable def c243tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d20045e9300678117a4c7b1e045e9320c78117a4c831e0001081f4800004200000000040006780004087b1e00010821480000420
noncomputable def c243tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63e88bce1718fa000885ca4280022170cfa22f385c7d2179de9321485e77a4c019f79de931ec7de77a4c831f79de930cfa000885c
noncomputable def c243tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287071230540) c243tlll c243tllr
noncomputable def c243tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4180022ef40030008bbd33d80022ef58f60008bbd00000008a0400022f328133e93bce1718fa4ef385ca4293bce1700004ef3281
noncomputable def c243tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18fa00085c163d93bceef69064ef3bbd33e800217040034ef3bbd33d88bceef58f622f3bbda4188bceef4cf64ef3bbd
noncomputable def c243tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 841956285) c243tlrl c243tlrr
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820219549788) c243tll c243tlr
noncomputable def c243trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b1e042d948000004530200017994c08067810b65233e93bcd7058fa4ef35c133e88bcd7058fa22f35c1a4288bcd70690a4ef35c1
noncomputable def c243trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd3bcde5e1485e6b652000c0009e5c00322f37977b1f79ad94a0c7de6b6527d20042d94a148010b652019f79ad949f485e6b652
noncomputable def c243trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252577224274) c243trll c243trlr
noncomputable def c243trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4193bcdebe90622f37af33d93bcdebd8f64ef37afa4180021ebccf622f37af000179de66ccf600087af63d80021ebd8f622f37af
noncomputable def c243trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21485e779b37b1f79de6ce0c7de779b37d2179de6ce14801179b37b1e045e6ce0c781179b37d20045e6cc067de779b3
noncomputable def c243trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27784214963) c243trrl c243trrr
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1145243) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820182934977) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x521463e867d21483e90831ef63c067d20c63d867b00030000), c243t⟩
theorem c243tlll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlll.values = true := by
  decide +kernel
theorem c243tllr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tllr.values = true := by
  decide +kernel
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287071230540) c243tlll c243tllr (by decide +kernel) c243tlll_closed c243tllr_closed
theorem c243tlrl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlrl.values = true := by
  decide +kernel
theorem c243tlrr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlrr.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 841956285) c243tlrl c243tlrr (by decide +kernel) c243tlrl_closed c243tlrr_closed
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820219549788) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trll.values = true := by
  decide +kernel
theorem c243trlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trlr.values = true := by
  decide +kernel
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252577224274) c243trll c243trlr (by decide +kernel) c243trll_closed c243trlr_closed
theorem c243trrl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trrl.values = true := by
  decide +kernel
theorem c243trrr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trrr.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27784214963) c243trrl c243trrr (by decide +kernel) c243trrl_closed c243trrr_closed
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1145243) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820182934977) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 15168799247
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f403fd03fc4003d300f43fcc000c430cc0000030000cf3003f1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03fcc3ff3000fc00f30c3cc00c203ff4cffd03f0833f3
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 15168799287
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19b55d6511b27d57592c7c9f55d64b006681159447c9e0001081b27811592c0000000040006680004086c9e0001081f27811592c
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f922ababd33640022af64f90008abd33648aaeaf400322abab500008ac4a040002eb1281000c0022ad40032eabab5
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c9e045572c000011589b000155d626c06681155cb000c0009a5c00322b169793e4baaeaf4000004530200015894c080032eb1697
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f92eab7d733648aadf5e4f922ab7d73364baadf5ccd900087d7019b55d572db27d5755cb7c9f55d572e4f900087d7
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140908115403) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882933152445) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5575022abac5158aeab455600200010000), (unpackWindows 7 3 5 0x127c8cd93e4f6c9e03340030000), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140908115403) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882933152445) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 15168799427
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310fc7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0ff33ffcff0f080f330f7c3d030803f
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 15168799487
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0fc7ffc00c403df3f3c3c33f3c000000c0030f0ffc
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc0f300fc3c2f3f40c2f0cfc3f
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 15232799267
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c200f0800c2c00f4c002c03080031c00c4300c000003000cc030003d
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ff000ff003f003fc00f3c03cf33c230f0833c2c00ccc0f3
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 15232799427
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03083c203cc03100f7c000000c0030f0c3d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 16387847267
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c4303100cc400cc0000000c0000300031
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0033000fc00ce003080cc20003803ce
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 16387847287
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f000cc003f0033800c20330803ce00cc400310c0c4000c0000000c00033030f1
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 16387847367
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc4cf100c4c310cc430c03303c000000c000303cc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33303cc3f303383ce00083020308033
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 16387847387
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c430c00000c000300cc
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc3ce33c40c20338033
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 16451847467
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03f03380c230383ce33c403130c403c000300003f0c02
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 15363847527
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3103f03fc00c403c00000c00f0033c
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3ce00fc0c23cc4cf13fc40ce
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 15747847587
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf310ff003130c433c000030000f00fc
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fc3ce3fc40c203380c3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 15811847587
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc40fc000003c0cf03fc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fc3ce3fc40c203380c3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 16387847587
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff003130c433c00003c000f00fc
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc0ce33c4ff103083ce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 15367175207
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc4f3133c403100000c00f00c31
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3ce00fc0c20cf40fd0ff40ce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 16074375207
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf403310c3c40031000003000003003031
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0033000fc00ce003080cc20003803ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 16074383207
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d30f40fd30c40f10000c0000c43f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0ff0f0800e3ff400203080ce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 16394247207
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f000cc003f003380cc20003803ce0000803310c3c400310000000c00c0c400c2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 16458255207
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff03383c2003803300080f13034031000300030c40c2
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 16458335207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff03383c2003803300080f130f40310003c0030c40c2
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 15379847207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f03080ce0f38f3133c4031000030030c4ff1
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 15383047207
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f03080ce0f38f3133c4c3100000310cc4ff1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 15450247227
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000000c00c4302
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 15450247247
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000000c00c4302
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 15450247267
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c2033800330c4002000000c00c4302
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 15450247287
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000c0c330c4302000000c00c40c2
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 15450247327
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000000c00c4302
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 15450247347
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000000c00c4302
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 15450247367
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c2033800330c4002000000c00c4302
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 15450247387
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000c0c330c4302000000c00c40c2
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 15450247447
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000003c00c4302
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 15450247467
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc0b031000003c00c4c31
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f030f0c300ff0cec308cc2033b003
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 15450247487
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20338c0300c4c31000300000f0302
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15450247527
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fc00c4c3100f033c00000c00f000fc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c30f0c03f03080ce33c4ff10c083ce
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 15450247567
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000003c00c4302
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 15450247587
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000003c00c4302
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 15514255207
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030c00d000003130c4302
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 15514295207
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030c00d000003130c4302
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 15514335207
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380c330c403d0000c0000c4302
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 15514375207
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3133c4ff100c4c3100000c00f00331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c30f0c03f03080ce03f43fd0c083ce
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 15578247207
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc00e03380030008302000003130c40c2
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15642247207
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce030c302000003130c40c2
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 15770247207
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f0f380c203380c33fc4f3133c4031000030030c4302
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 15834247207
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f0f380c203380c33fc4f3133c4c3100000310cc4302
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 16090247227
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f300c4c3100030003030302
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 16090247247
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0310000c0c00c4c31
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0f300ff0cec308cc203380f3
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 16090247327
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f300c4c31000000c3030302
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 16090247387
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce03ccc310000c0c00c4302
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 16090247527
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc43fc3ff00313cf00fc00003c030f0cfc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f03080ce33c4ff10c083ce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 16090247567
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce03ccc310000c3c00c4302
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 16154255207
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f330c4c0d000300000c4302
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 16154335207
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f330c4c3d0003c0000c4302
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 16218247207
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c20c0b3023c08002c00b031000003130c4c02
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff03303cf0f3033b0ce003b00e3038033
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 16282247207
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4210632000128418c9ef7800592e031e00164b98f7800592e000c00264b8065800048900000114c09ef58000281000000004018f5800028100000008a04000013261a
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7965083e001802ca0f80c7965083e7bdf28420f8006165083e63de59420f80064a1083e031f28420f98f7c21083e001908420f80c7c21083e7bdf08420f98f7ca1083e
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23397938) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc7ca107c363df2841f0def7c2107c3031f0841f0d8f7c2107c300192841f0c0030002597031e000169d8f7800059763de02ca0f9ef780b283e7bde000165c00642107c3
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7bde0015f2c00600097cb7bde02c9f0c0c780057cb63de0015f2c00600b27c3031e02c9f0d8f796507c300185941f0c0c796507c37bde5941f0d8f780b27c3
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128099739587) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53553604670) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x16459425084210001200140010000), (unpackWindows 6 3 5 0x1ef7b1ef031e00300030000), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23397938) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128099739587) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53553604670) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 16410247207
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc3ce03080ce03ccff13cc4cf130c40000f000310cc4302
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 16538255207
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f080ce03ccc0d0c08031000300030c40c2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 16538335207
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f080ce03ccc3d0c080310003c0030c40c2
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 15453447207
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0c0c03f0338ff103083ce3cc4c310cc43c000000c000c4cf1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 15517455207
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f080ce0c0c0f13034031000300030c40c2
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15517535207
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f080ce0c0c0f130f40310003c0030c40c2
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 15581447207
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f033830330c400000c40c2
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 15645447207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0c2000003130c40ce
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 15773447207
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f03383ce0c0ccf13fc4c3100000313cc40c2
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 15837447207
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f03383ce0c0ccf13fc4c3100000313cc40c2
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 16093455207
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc43c000000c03300fc0
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc0ce3fc430d03083ce
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16093471207
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce0cccc310000cc000c430d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 16093495207
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f033830d03083ce33c4c313cc4fc00000cc000c4ff1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 16093511207
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4c313cc4cf13300fc00000c003c00031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc0ce0c3400203083ce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 16093551207
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d030833dccf4f3d00c70310000cc0f300c31
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcf33fccc03fc338333330bcc2033b333
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 16093575207
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc4fc000000c03300031
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc0ce3fc433d03083ce
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 16221447207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fff3300ff333c3383333ccfcc2c308cc230c400000c703103080ce
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 16413447207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0f380c2033833333c43313cc403100000c030c4ff1
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 16477455207
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0c0c43331033c4ccc000000c000303000031
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc003f003fc0cce0030803c2003380333
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 16477535207
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc003f003fc00ce0030803c200ccc303d0c0c40cf13f30000003c000f0c0000c4333d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 16541447207
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f03383ce0ccccf13fc4c3100000313cc40c2
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 15779847267
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f000c03f03fb0c2330b0fec00b03130c4c0c000300000c40c2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 16419847267
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc002c00c430310ccc4330c00000c0c00c0300031
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fc33fb0033000ff00fec0308c0c2003f80cfe
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 16483847287
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308c3133c40310000c0c3333031
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fc3fe33080fec3fb3fe
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 15395975367
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4f0c33300310300cc00000c003c00c0c
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0fe0ff803f030803e33c403d0cf433e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 15395919427
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340c203f80310003c0030f0c31
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 15395999427
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0c203f803f00c4c310003c0030f0c3d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 15395847527
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03f83fe00fcff10cc4f3133c40c2
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 15786319207
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00800d3037c0d00c4c310000c00f003c31
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff00300fcc3f33fbcfe30fbc3e03f8003
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 15786399207
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00ff0c0f800fef000c303d3c008003100000f0000c0c400c2
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 16106383207
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff133c7cf10fc4c3103c40310000c00c0c70f1
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0203083fdcff4ffd03f70fd00f703d30f4cfd
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33f8c3ef0f80fecf08fc2330bcc20f0bfc2
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0fffffb0330ffb3fe3ff803f
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16426255207
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00800c2cccc4330dccc343031cc0c4f0c000000c0c0000c43331
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff00fc0cfef33fbc033cccf800fe0c0fb303e0ccfbc0fe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 16426319207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x308f0c20cc37330d3c00b30310ccc4003100000f0c00c0c73331
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffcc3ff00cc003ff00ffc0fe033fb333ecc0f8333e003fbccfe
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 16426335207
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03f30fbc0203080fe3cf4c310cf7cc00000cc000c7f3d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 16426399207
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cff0c0f800fef00cc333d3c008003100000f0c00c0c400c2
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 16490247207
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc020308cf1000003130c7cf1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffec0cc3fe03f8cfef3f8ffe
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 15411847207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0fe3fc40c20ff83313cc403100003c030c4cf1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 15415071207
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd0ff340ff10ffc430cd0c3c403f10000000310c0c433f1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0ffe33ff8003f303f803fe03f08c03e003f8c3fe
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 15415079207
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65cdb36c1000136cde6406580b36c15c1602cdb04065800048900000000401705800028100000008a040000133799
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x99bcc09705b66d84d00000114c09705966d84d5c160016134065800984d019659b6134065b66d84d
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582105835201) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b8366d9ae82e059b66b8003366d9ae32e0d9b66b8003166d9ae32e000166ba0b800059ae000c00266b8cb8166d9ae
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd36cd6fe0b84db35b7000c04cd6fe0b800b35b7000c000965ccb800005a732e002cd6dccb84db35b7
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248415380887) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57078530) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db3026602cdb36966d001200140010000), (unpackWindows 6 3 5 0x20b819705c16032c0030000), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582105835201) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248415380887) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57078530) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 15415095267
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ffc00c203f0800fe0c0c403f100000030c000c430cd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 15415095467
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19a00012240002e2b899ab9a0000a04d575e32ab4755d78caad00000002281755cb8caad00032e32ab4355cb8caad1d5700b2ab400000000400d5700b2ab4000c04caad00035e32ab4
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19a00265740000045302abaa02de2e6aeade2b8b901aa02de2e6ae6800595dabaab8ae2e6ae696f192d01aab8ae2e6ae6c57192d000004de264066c57192d019a5bc64b406ade2b8b9
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98744473) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x755d15c575800316f15d6000d15c575806a96f174aabaa5bc5d28d5745715d601ab15c5d2aaea800574a01aa0025d29d570005bb600009bc4c08d570005bb6000c0026edaaeac57174a
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d5700b76c7000c04ddb1dd575e2b6c7000d78adb1cd575e2b6c7355c02ddb1c0032e2b6c7355cb8adb1c0030002697755c5bc5759d570000697355c0001a9dd572e2b6c7
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 916731139542) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72815362) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9b80b72de315c6f15ae2b001200140010000), (unpackWindows 6 3 5 0x2aea80d5755c6ab80030000), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98744473) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 916731139542) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72815362) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 15415151207
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ffc0fc23c0f800fe00fc430fd0000000310c0c400c2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15479159207
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c310fc4031000300030c4c3d
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0300fccfe0f080fef3fbc3f
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 16119159207
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c310fc40310003c0030c4c3d
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3300fccfe0f080fef3fbc3f
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 15418255207
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c203f803f30c4c0d000300000c40c2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 15482271207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c0080c2c308c310000031c0c4c0d
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff0fecf08fc203f8003
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 16122271207
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002030b00d3034002c0c4c310000c0000c400d
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03300ff03f3f080fe33083c2cf0b0fe
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15482279207
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2030b0c23308c310000031c0c4c0d
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0033f080fec3f803f
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 16122279207
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b00d30340c2c0c4c310000c0000c400d
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffc3f8033cf08fc203fb033
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15418335207
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c203f803f30c4c3d0003c0000c40c2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 15482351207
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080c2c308cc230c4c3d0000031c0c7c02
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff03fb0fecf08fc2ff0b003
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 16122351207
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c230f4c02f008c3100f40310000c00c0c703d
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cc03fc0fffc203fb3c2f3083c23f0b0fe
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15482359207
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc20f08ffd33f7cfdfff7c3130f4031000300030c7c3d
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffffff0fc0fff3ffffef00c3fe33fbcfe3ff803f
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 16122359207
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f080fef0ccc3df0f40310003c0030c40c2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 15485447227
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080fe0f0c031000000c0330c31
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 15485447267
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c300fc00300f80fe030cc3100080cc000000c00c40c2
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 15485447287
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0cc3100000cc00c40c2
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 15485447327
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f03f8ff103083fe3cc403130c40cc00003000f30cf1
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15485447347
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f03f8ff103083fe3cc4c310cc43cc00000cc00c4cf1
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 15485447367
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c300fc00303080fe030cc3100080cc000000c00c4302
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 15485447387
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc40cc00000c00f003cc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fc3fe3fc40c203f8303
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15485447527
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3c300fc0fe3fc40c20ff8f3130c43310ff00000f000fc00c4cf1
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15549495207
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f03f83cd03083fe3fc4f3133c4031000030030c40cd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 15549575207
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3c300fc0fe0ff40c20ff8ff13cc4cf130c40000f000310cc40fd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15677455207
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0c03f30c4c0d000300000c40c2
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 15677535207
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0c03f30c4c3d0003c0000c40c2
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 15805447207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3fe03080fe0f0cf3133c4031000030030c4ff1
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15869447207
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3fe03080fe0f0cf3133c4c3100000310cc4ff1
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16125447227
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2c0c4c31030bccc000300c3330031
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3f3080fec3fb3f3
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16125447287
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc230c40c2c3080310000cccf333031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f303fb0fe0fccff3
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16125447327
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0fcc03f03f8ff103083fe3cc403130c4ccc000030c3f30cf1
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16125447527
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c43fc00003c033f0ffc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f300fc0fe33c4ff103083fe
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 16317535207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fc0c203f83f330c4c3d0003c0000c7c3d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16445447207
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0ff80c203f83f333c43313cc403100003c030c4ff1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 16704647207
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc2c00c03f30080c20000031c0c70c2
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 17024655207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c00d0000c0000c4c02
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 17024663207
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c00d0000c0000c4c02
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 17024671207
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2000f00300340020000c0000c4c02
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 17024679207
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308003c00c00d0000c0000c4c02
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 17024695207
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c00d0000c0000c4c02
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 17024703207
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c00d0000c0000c4c02
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 17024711207
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2000f00300340020000c0000c4c02
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 17024719207
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308003c00c00d0000c0000c4c02
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 17024735207
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 17043943207
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c0230c4f3100f4f0000c43000000c00cc03031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff0cec00ccc2030b0c2033b303
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 17053543207
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f430020f0c43331000f43300000c40c000000030000f0003031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f30c0cc0c33330cc0033300c00ce0cc0800c2033380303
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 17085543207
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf40c3d030c43c310fcc43f00000c43c0000000300003c003031
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33c0c03c330f0c0cfe3000c00c20f0083f02003f8cc03
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 17024751207
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 17024759227
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17024759247
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 17024759267
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0308003c00c03d000800c0000c0000c4c02
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c390M : Machine 4 := unpackMachine4 17024759287
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c403d0000c000030c02
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 17024759327
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 17024759347
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c000030c02
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 17024759367
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0308003c00c03d000800c0000c0000c4c02
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 17024759387
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c403d0000c000030c02
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 17024759427
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 17024759467
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 17024759487
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 17024759527
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0cc3000cc00f30000c0000003000cc00030c0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf40031300f0033c30cf00331
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030f30b3cc23000f30c2cc00800c20c3080cc2
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cff3cc30c30f30c30f30c003f
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 17024759567
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 17024759587
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f43002000c40c31000f43300000f03c0000000300000c000c3c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0cc0c00c33030ccc030f00cc0030cc0800c20c00cc303
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 17024775207
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00cc73cc0000c4003d0330030c0cc3033000000003000003003cc0
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003fcf308c003300ff30c20330800c20c00b30020c3083cc2
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 17053583207
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c0ec00c03d30080310000c0003c40c2
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 17085583207
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c3ec00c03d30080310000c0003c40c2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 17024791207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c00c03d0000c0000c4c02
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 17024799207
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0080c31000f40c3d00c0033000000030000f0000031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0030cc0c3000fccc030cc0800c23000cc303
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 17091847327
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080cec00cc31000000c00c4c02
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 17091847387
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000f00330c4c02000000c00c40c2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 17091847527
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc4c0230c4331ccc433c00c70c000000c000f3031
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff0cec00ccc2030b0c2033b303
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 17091847587
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c2ccc4f31300b03130c433c000003c00c4331
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccff0c300ff03fc00f30333080cec3380c3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 17095095207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080cec00c00d000003130c4c02
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 17095175207
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4c02ccc4f3100f703130c70c000000c000c4331
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0ff0cec00ccc2030b0c2033b303
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 17107847207
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0833310c0083c020c0c40c31000000300000c43c31
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3030cccc3000fccc03003380cce3000cc303
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 17111047207
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308f313008f0230c43310000031c0c7331
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fc00f30333080cec33b0c3
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 17117447207
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30830020f0083302030c43c310000000310c0c43331
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3030cccc3000fc030303338c0033300cc303
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 17123847327
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203fb00300c4c31000000c3030c02
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 17139847227
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc81a5998ca5819530021381d1532066359a4c4153166635901532000021a4c3206886632960654c2198d640415308663590000005998d618000000000080000002198d6183206800007880654c5998d640
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x85180800008d6146023105598d664c5532066328f6954c80001e3da401950002193131054000864c400000000850119532359381d1054c8d64e0740000198d61404019566359931
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287298961072244) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x31054000031e8654c8ca3d0820065566633169531d0002136654c7598d64d9800068d66635654c4235998d5800060086635631054866330a8c4155998cc2a54c4002198d5801952198cc5a
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x195323599763d054c8d665d8f54c40001e54fc654c00865d8f415300219763c0006000095170001998d6545c654c0000080319530078f4209054c01e3d082415300000200d53106632953f
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287301311910018) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1739461757962) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5998c86630007a35990086598d6663280008000080000), (unpackWindows 8 3 6 0x54c80c41500655531041530654c000180000), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287298961072244) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287301311910018) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1739461757962) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 17139847267
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68800050a00000114c08000764530201a28bb2aa400057b228101a20022aa4068b2ecaa93455765d9a0d155d8fd643454045d9a000032bd9180000000040000022bd9183454043f5900000002281
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404573dcd155d95cf7000c000a25e2acb2ec7d63454000100c00357b28978ab20021f58068a2bd54a01a2caf55280030115ec68ab48bb2efa2ad32ecbbe000d7657b1a2aca2ec7d6
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382901578686) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a8af6ecb8117bb2a0456bd932ec45d800200010000), (unpackWindows 4 3 5 0x1a268a80030000), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382901578686) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 17139847287
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd1532bd668d5d4caf59a3575758fd5c34548af59a357522bd6683454043f573575010fd5c0000000040000022bd9180000caf6460d15758fd5c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15aba2bd53256aecaf54c8000764530201a200014295ab8000c2256af5eb2aa55ab8008ae100015ec8a040688008aa901a35eb2aa40000045302
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ad7595edebab5d657b7aeabd7ac7d68ab40457b7aead0115ede8aae0021f5aeab80087d6000dd657b18068a2bd54a01a2caf552a2abd7ac7d6
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd157595bf7d5d5d656fdeead57acbbf34540456fdf5750115bf78ab40022efeead0008bbfd5f0000100c0030002897000d5eca25e2ad57acbbf
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990343171) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806444742) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x32bd457bd65408ad7b2af5800200010000), (unpackWindows 8 3 5 0xbab515695ab80d1d5d468a80030000), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990343171) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806444742) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 17139847347
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114c080006605302019e00226a4067a1b69a9019f66da6a4cf536cdb5400000008a040005a7981800000000400000227981833d40436d500004f30281
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d4044eb9ccf536d3ae733d4000100c0030002797000d3cc1e5deaa80086ce7aaa86d9b38067a279542000c044f2f800336d3cbe019f69e5509eaad9b66ce
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070986) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4f289e6cdb21b66da6044e79836cd021a00200010000), (unpackWindows 4 3 5 0x19e67a80030000), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070986) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 17139847367
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a20001428068a1fab2a00000114c08068a1ecad901a2c7b2b64000764530200015ec8a04d153d8fd6400000008a0400032bd9180000000040000022bd9183454043f5900688008aa9
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404573dcd153d95cf7346c043d9ac0030002897000d5eca25cd1b3d8f66b8ab2c7b1f5a2ac80087d68ab287b1f58068a2bd54a000c0457b180033d95ec601a2caf5528d150000403
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28103912234) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a8af5eca8115af64f63c087b1ec43d800200010000), (unpackWindows 4 3 5 0x1a268a80030000), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28103912234) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 17139847467
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc00fe0cf0b303e3000c00c203cc43002000c4000000f00c0fc0c0c40cc2
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17139847487
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14d6a2bd6ec6b5a043f770d1522bd6ec8a9a8af5bb22a6810fddc0000000040000022bd9183454043f7714d6810fddc
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15bb8000c2200000114c08000764530201a200014295bb8008ae100000008a0400057b228101a20022aa5bbb8008ae1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844322227948) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1500004038ab60457b794dd8115ede6b760457b794db80087d6000c0457b18068a2bd54a8aae0021f59adb80087d6
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad68115bf734540456fde2a68115bf7535a0456fdd4dd8008bbf000c000a25c00357b28978ab60022efdadd8008bbf
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812857218051) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757522978) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x115e8115af6400200010000), (unpackWindows 12 3 5 0x6b76a6ee2adb77756ee0345ad6a9ad8a9a68a80030000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844322227948) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812857218051) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757522978) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 17139847547
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3080cc20ffc40f310cfc43002000c4c3fc33ff00fc00000003c0303f03031
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0f3f3000c003f303ff33fe03ff800fe0ff0b303ecc3fb3ffe
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 17139847567
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc00fe0cf0b303e3000c00c203cc43002000c4000000f00c0fc0c0c40cc2
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17143095207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf310fc4031c0c4c310c0330000030003000f00
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cd3008f0203370cd3fc400dc0343cd
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33f83fe30f8f3e0f0b3c23f080fe
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcc0f0c3cf0c33f
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 17143175207
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc733100c703130c43c0cf030c000000c03300fc0
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c20ff73fd300b33d03f4ff10fc73f10cf70fd
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffec3f8cfe0ff8c3e3cfb3c233083c23f080fe
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcc0f0c3cf0c33f
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 17149447207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff000fc0f3f3000f303e003f803c303308300200308303100000003103cc433c2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 17344655207
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc00dc0340310000c00c0c4c02
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 17344695207
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc300200308c033000c4000d000003000cc000c00d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 17367103207
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc20c3083002cccc4c00dcc00b303100cc400310000330000c0c43331
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300cc003f300fcc0ce0333b3cc2033083cc200338ccce
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 17399103207
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc40ff10ffc433f1cfcc403f1ccfc40f310ccc733310c0c40000cc0000031cc0c43f31
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0b3cc20cf080cc20c30b30c20f30b300233f34300230f34c0cd3333403cd03f3400c2
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff833feccff83cfe033f8ccfecf3f830fe003f8c0fecccf83fc2cff0b303ecfcfb30fe
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff333fccf3f303fc03ff30cfcc03f00cfcc0330fffb3ffe000fc0f3f
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 17402303207
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b00d30080c2c0c4c310000c0000c400d
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff03fb0fecf08fc230fb033
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17344711207
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fccc2030b0c200cf002c034002c0c400030000310034c02
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 17367143207
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c2300f43002cc00803310ccc40031000033000cc0c73331
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f303380cce033083cc2cf308ccce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 17373543207
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4031c0c4c31f300fc00000c003303fc0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2ccf4f3d300b03d3fc7ff100f433d
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3308fc2303b0ce
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03f0ccf3333ccf03f
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 17399143207
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c4c310000c0000c7c31
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30083fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33fbfc230f80fe0f0b3c2c308cc2f308fc2
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0fffffb0330ffb3fe3ff803f
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 17402343207
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b03d30080c2c0c4c310000c0000c403d
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff03fb0fecf08fc230fb033
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 17344775207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d000c40331300f40cc00f30030c0000033000cc3033cc0
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300cc003f300fc0cc20f30830c2cc00800c2cc30b3cc2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 17351183207
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc70f133c70310000c0000c40f1
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083fdcff40fd3fc403dc0f70fd
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38c0e333b3c2c308cc20f08fc2
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3b03300fc0ff
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 17354383207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c00b03d0008c0233c40f1c3c40310000c00c0c403d
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fc033c0cf03f0f38c0e0338fc20f0b3c2003b3ce
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 17357583207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c200f703d30080f1c3c40310000c00c0c4cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f30383ce0f0b3c23f0b3ce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 17367183207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfc03ce0cf0b300e300cc00c2300f4300203cc40000cc00000310c3c40cc2
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 17383183207
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c70f133c70310000c0000c7c31
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff7c3d3fc403dc0f4cfd
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfecf08fc230f8cc230080c2c3083c2
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcff8ffec0cf03f
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 17386383207
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30b0c2330bc02c0f4c02030bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333ffbffe00fc3fe33fbcfe30fb3c23f0bfc2f0fb3fe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 17389583207
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02030bffdcff4ffd3008cfdf3f40fd30f7c3dc3f43fd
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ffbcfef0f8cfe0ff8fc2ff083c2330bcc2cf08c3e
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fc03fc0cfc33c0ff0ff
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 17399183207
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc70f133c70310000c0000c40f1
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083fdcff40fd3fc403dc0f70fd
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8c3e33fb3c2c308cc20f08fc2
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3ffb03300fc0ff
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 17402383207
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c233083c2030b03d300b0c233c40f1c3c40310000c00c0c403d
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ff3ff83fecffb0fe30f80fe33fb033
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 17344791207
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc03dc0f40310000c00c0c4c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 17344799247
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4c02f0300310000c003033031
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 17344799267
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02030803dc0f7002f0300310000c003033031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03fc0cc0f3330bcc200cf0f3
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 17344799287
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f4c02f0300310000c003033031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 17344799327
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc003f0c00800c2300ccf00c000c4000c0000330000c030c03d
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 17344799387
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030803dc0f4c02f0300310000c003033031
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcf300ff03f03cf0f3330bcc2c0cccf3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 17344799467
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803dc0f4c02f0f00310000c0030f3031
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf3f3cc03fc0cc0f3c308cc2f30b0f3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 17411847327
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f033b0c2330b0ce300b03130c400c000300000c40c2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 17411847527
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b30020ccc7303100cc73331c0cf3003c00cf00cc000000c0c0333000031
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f33338c033300ff3cc2303380cc20c30b30c20f3080cce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 17411847547
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080f1c3c4c0200c7031000300000f0c31
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03f30380ce0f0b3c23f0b0ce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 17415095207
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f033b0c2330b0ce3008c3100340310003000c0c40c2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 17415175207
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b300200cf73331c00f7033d00cc40031cc0c40cc000000c0c0333003331
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f33338c033300ff3cc2303380cc20c30b30c20f3080cce
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 17427855207
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b802e954016e00ba55005a229ea8c0068aa7aa3005a2a9ea8c006880baa3005a202ea8c19970000508000000004019970000100665c00014a00688a7aa30
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd3d5391400b4f54e458b32002a6e40031754e45002c5d5391400000022818b320001c5416e2a7a55005b829e954006e2a7a5508b120000a062cc80029b9
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29538886992) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5a202e98a81688a7a62a0001a54ec68d160005d26b458001749800b4f4a9f100000114c0800b174a9f18b320029d34003174a9f1000d3d2a7c4068800060a
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb458014f3aed160153ceb002c5d2a33c00b4f4a8cfb45800173aed160153d663458000120ed160053d660001a54ed68d160053d663458054f5980030002897
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96815523370) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2391357269837) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9e853d00ba02a6014e7a5174a001400140010000), (unpackWindows 8 3 5 0x8b32005816880d1b45868b00030000), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29538886992) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96815523370) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2391357269837) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 17427863207
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3002cc00b0c0dc0cc40c0d330370031cc0c73300000003300000c40331
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0cff003f300cc003f300ff0cc23330830c2c0308c0c203308c0ce
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 17427871207
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62ae5c4a2c5eab8000615d2ae0001854000000228161920000a05ea4800028162ae000185406d4a38928019f28e24a0147ca38928051e02e24a0000000010055d802e246006780b892855d928e24a014d4a38928
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x291c4a3a74abc712645000d1c4a3a58abc7126457aae5c499174ab97126457aaf1c4991400a4712d3d00285c4b4f40034712d3dd2af1c4a2c74ab97128b162af1c4a2c5eabc7128b1000c5c4b4f58ab9712645
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107645175985) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb15894717814d4a3854a00018946948147ca3854a053402e15295764a3854a01b528e152814780b854aa3d4001709957600b854abb0c00170980000045302019e00014280006251a1a33d4001709806d00b854a
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6958946f8e8f56251be336958946f8e9a50005be3a3d40016f8cda50005be3bb158946f8c00a47127c7000c0009e5c00a17127c7bb0c000120e8f56251c5e3695894717a9a56251c5e33d4000120eec50005be3
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890503502942) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474784396034) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x947002e23891712c4a200140010000), (unpackWindows 17 3 5 0x29a01b5a55deabb15700280a3c067aaeca6946d2a8f519eabb1576180030000), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107645175985) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890503502942) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474784396034) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 17427879207
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2140400006de499194462400001404000655b7928029d3956de4a011289000005010001856de4a0001914957962874e45255e58a00191005796280000000000801d3910057961874e44015e58a0a74e15b79280
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x21460200001e4991808e80d79255b793a03400056de4680d79255b7974e4400001809129d00014e6d44a75e49539b4000655e5a0450001857968114a74e15e5a04529d3957968114680d00015b79
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301942339573049) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x644a79255e7639129e49579d8019155b78a4a0064456de2929d39115b78a4a74e4556de2929d3a00056de3600681255b78d8e44a00015e263911800057898644a00015e2600680015b78d9d3a04956de36
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x644a4956dd7b39129255b75ec644a0056dd7b74e81255e356c00066de4916739128015b75ec01a000578d5b74e80015e356c000600009117191280000240ca74e0000111729d39b792455c01a049578d5b
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250989298845955) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1722281888266) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x156de15b79255e00579255b0056de4956de480005000080000), (unpackWindows 11 3 6 0x1d3a000681129d74e44019129d38e44a19128e446000180000), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301942339573049) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250989298845955) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1722281888266) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 17427895207
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec880b45c97b2345d17240004ad2281000c5a4acf40032e92b3d019f45d24c1ec48000281000000004000005256918019e02d24c00000002281
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf616928db33d8ba4a36ccf60000483000c0009e5c0034ad279733d85a2e918cf62e8ba4600016914c08067800060a33d80016898067d25664a
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a8ba00b495a4ba48b492e8b2d1600140010000), (unpackWindows 4 3 5 0x19e67b00030000), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 17427903207
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc73f31030c43c31cf0c400310c0c433000000003000fc033031
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330d33c34cc0dcf034c30d30037300dcf3c733f1cffc40c0d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338ccce0fc0800c20033830020f00b33cdcc3373ccdcff343302
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3333f38c033330ccc0f3
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 17427911207
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc733310f0c73031030c73c31000c433000fc003c0000000300000c003031
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33733cdcfc373c0dccc3730cdcc0373ff1000373cf1cfcc730f1ccfc40c0d
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3338ccce00338c30e33c38c0ce300383f02003083c020000830020cc08cc0e
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fcc3f3303ccccf333fcccc3330cccc03333f380033030cccf33
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 17427935207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c230338c033cc0c40c3d000003300000c43002
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c468M : Machine 4 := unpackMachine4 17427951207
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f73c3d030f4cc3df30f40031cc0c733000000033003cc03303d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cc003f300cfc033303cc00c23033b33023c00833023cc0bc0ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 17427991207
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c73331cfcc730f1000c730310000033000fc033c31
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fdcfcf730fdcf3f73c3dcffc7303d030f7333d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfce30338ccce30f383f020c0083c020cc0800c2
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30fcccff3000fcc0f3330ccc33333cccccf3
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 17431047207
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc3083002cc00800c200cc43331000000031cc0c73331
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc003f300fc033f03338ccce0f30b3cc230338c033
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 17434255207
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b302c0c4c31000300000c4c0d
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300ff0cec308cc2033b033
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 17434335207
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b302c0c4c310003c0000c4c3d
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300ff0cec308cc2033b033
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 17437447207
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce3f08c0ec308c020308cc23fc4cf1f3c7031000003130c7ff1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0cfc03fc0ff33fcccf0330ccf3ce33383ce3f38f33
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 17459879207
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0c0080f0dc3c34cf0d000c700310000033c0ccf033031
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff03f3000ff003f303f8c0330030b00c23030803f3
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 17459895207
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec880b55c97b2355d57240004ad2281000c5acacf40032eb2b3d019f55d64c1ec48000281000000004000005656918019e02d64c00000002281
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf616b28db33d8baca36ccf60000483000c0009e5c0034ad279733d85aaeb18cf62eabac600016914c08067800060a33d80016a98067d65664a
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595aaba80b595a4bac8b592eab2d5600140010000), (unpackWindows 4 3 5 0x19e67b00030000), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 17459935207
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c2303f8c033cc0c40f3d0000033c0000c43002
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 17459959207
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd0fcf4ff3dffcf40031cc0c4f3c00000033c0fcf000f3d
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc0fc33f33cfcff3f3f03f8c033fc00800c2303fbc033
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 17463175207
noncomputable def c478tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0333c003f033cc0000000cc00f30033c0
noncomputable def c478tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc733f103fc40f31000c7303100cc433f1
noncomputable def c478tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c478tlll c478tllr
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330830c2cc30b300233ff4300200308c3fd333f403fd33cf4033d30cf40f3d303f40ffd
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccffb3cfe0cffb30fe303f830fe0f3fb333ecff0b303e03f0b3cc20cf0b33c20ff0b3f3e
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff33cfcc0ff00ffcc33f300fc033f300cccffe0fffb3ffe000fc0f3f
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c478t⟩
theorem c478tlll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlll.values = true := by
  decide +kernel
theorem c478tllr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tllr.values = true := by
  decide +kernel
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c478tlll c478tllr (by decide +kernel) c478tlll_closed c478tllr_closed
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 17466247207
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2030b0c23308c310000031c0c4c02
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff0fe3f08c3e03fb033
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 17664655207
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d0c008033130cc4030d0c30330c00000000c0c03000031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f033083cc20030830c2cc30b3cc2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 17693463207
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c0ec0cc30d30080310000cc003c40c2
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 17699863207
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d0c3730d00c70310003c0033000f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0cc03fc0ff3c2c308cc20f08c3e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 17725463207
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c3ec0cc30d30080310000cc003c40c2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 17664671207
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c0cc30d0000cc000c4c02
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 17725479207
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfcc0330cf0b303e003cc00c200c343002000c400000c30003c003cc40cc2
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 17664695207
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf008330200c340f0d0c00833c00ff0030c0000000c000f3000031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3300308c033330ccc0f3
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 17664703207
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf008330200c340f0d0c0083fc0000c43cc00000030c00cf000c31
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3300308c033330ccc0f3
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 17664711207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30083c020c008030d30c373002000c43cc0cf30330c00000030c0033000331
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f00cccc333300fc3cc2cf30b30c20030830c203308c033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 17664719227
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x680d62271b0681c009614884ca7cd34d6161329f009358584ca7c934d616001a025889c6c1904cd34d60a06413009358281904c934d60a000006226d818000000000080000006226c2000064c000960a000066226e04c
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1b085180800006d81460219328d35889f401a035850f7119328935889f400000021460200640d358893400060096224d0064093588934000089b085011a070d35852200000000085010000226d8140401a025850f71
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114470086382728) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1a26d84c5c000025889b1b0001800024c5d329f34d6168a193280000240c000689b093174ca7c02585a2801936226ca6200019850f4208641324d60a520064d889b2828641300960a521904cd3582949329f24d6168a
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x64ca25889f6f19328d6227dbd04ca34d34d6341328934d358ca7d624d34d6329f58d34d358ca7d600024d6341328024d358c000635889b430064096144cfc01903585133f413280009358ca7d600934d63
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1731769965355) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1730871822858) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x3588896226226e26d834d60935800960d61425850d34d24d34024d0002626c2000080000), (unpackWindows 8 3 6 0x681329f1904c01930064064ca000180000), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114470086382728) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1731769965355) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1730871822858) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 17664719247
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1a3d614040000000085010000206421405129d3565564844a75654d5921129d2565564844a7555955921129d34d3564844a74024d5921129d24d3564800644000958a00000000002000000168190800000081a3d6180001968197911129d54d35648
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1129d3568126a00646068f2969129d2568126a006440000282800006421460200000f585180801915a064a0a19129655681d4644a34d5a07519129535681d4019e55681a650067895a06994019e35681a6519128935681d4000000214602
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25779609669) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa75200934d5b19129681a74fca75200024d5b00644d5a064ac000668f591170000095a0646c01915568192b000180002445d129d59559282191280000240d129d34d5928244a7402564a09129d24d5928244a7553564a08000681909117
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa7525955958329d48d356560ca75254d5958329d480256560c644a55681d6700019681a3deca75224d595831912895a0759ca75235654d5b29d495595356ca75259534d5b29d48d34d356ca75254d34d5b29d489595356c644a35681d67
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183971246984539) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301941928759914) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x55680d5a025681681a5a065655668f59535634d58935600959559535654959581a3d654d54d34d34d24d34024d000260642000080000), (unpackWindows 5 3 6 0x1129d00644644a000180000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25779609669) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183971246984539) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301941928759914) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 17664719287
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810001cb88a062acb5ada488ab296b6920daca5ada4836b2d6b69200035397d448ab204b6920000538fa1800000000400000539710001a200268a0dac812da48
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a34e3d54a2ac81349720000fa14c08068800050a01a34e5d42806d35b4e6500000114c0806d25b4e65000c04d3914d1525b4e653454d6d39940005c45302
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119489153) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x34549a732fcd15369ccbf000dc7d225c000269cb9b01a2da72eacd150000483000c000a25e2acb5b49728ab296d25c8daca5b497236b2d6d25c800372e2897
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b4da7337c003369c7eb34549a7337c06d269ccdf3454da7337f59925ad6d35664d6b5b4f599012d6d3d6640025b4d599012d6d3566496b5b4f59935ad6d3
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484179674835) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939659577714) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xda7134e5397e3e8d6d12da0134a71ed6b52d6812d0013cb880010000), (unpackWindows 7 3 5 0x368dacc55901a268a80030000), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119489153) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484179674835) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939659577714) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 17664719327
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ab377b692000000022818ab296b69222acb5ada488ab2f6b6920068f2efa28000d4e5f51000072faa1800000000400000539710001a200268a22ac812da48
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68800050a01a34e5d428000004530200017114c080006a85302345496d3994d1535b4e6500017d50a040030134e45000d77d3914d153db4e65
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120464001) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x269cb9b0000fa72e6c0030002897000dcb8a25c0035f548978ab2f6d25ca2acddf49728ab204d25ca2aca5b49728ab2d6d25c8d150000483
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd153e9ccdf34554e5dfad59972ef6d334549a7337cd15369ccdf5664d6b5b4d5993dad6d356640025b4d599012d6d3566496b5b4d5995ded6d3
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28108770219) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28172068178) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x3e9c6d389a7397d5397bea977d1eda35b44b6804d3977dded7b5ad6b52d6812d0013cb880010000), (unpackWindows 5 3 5 0x455901a268a80030000), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120464001) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28108770219) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28172068178) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 17664719347
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040007b222818bb696b69222adb5ada488bb6d6b69222ad812da488bb604b69200688009a280000000040000053d9100000d4f679122ada5ada48
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68d3d950a01a34f65dc8000644530200019e5cc08068800050a3454d6d3db4d1735b4f6d000c04d3d14d1525b4f6d345c96d3db40000045302
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 129223577) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a2da7b2ed5b900096d3000dec8a25c000269ec9b01a2da7b2ae2edb5b497a3454000120e2eda5b497a8bb604d25ea2ada5b497a8ab6d6d25e80030002897
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd15369ede7345cda7b79c0037b3c8df34549a7b79cd17269ede776e496b5b4d5b935ad6d356e404b5b4ddb9012d6d356e496b5b4ddb935ad6d3
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042525423315) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2383037024634) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1b4f269ef6794f65ada25b40268d6b52d6812d0013ec880010000), (unpackWindows 7 3 5 0x1176e2ad80d1345c68a80030000), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 129223577) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042525423315) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2383037024634) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 17664719387
noncomputable def c494tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22aca5ada48000d4e5f5122ac812da48cbb204b69200688009a28000000004000005f5710000014e5c4000035f57d44
noncomputable def c494tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228134554e5f5915975397d64765d4e5f5915975f57d648ab2d6b69232ecb5ada4834557d5f591d975f57d64
noncomputable def c494tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3499498330696) c494tlll c494tllr
noncomputable def c494tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x453023454d6d399559735b4e65765cd6d399559725b4e650001cb88a040030134e45345496d3995d9725b4e65
noncomputable def c494tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ec81349728ab34e5ddab2ecd39776a8ab204d25ca2acdf5776a01a20001428068df5750a01a34e5d42b2ecdf5776a
noncomputable def c494tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96752386) c494tlrl c494tlrr
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112075393) c494tll c494tlr
noncomputable def c494trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x72fab9b000dab8a25c00372e28970001abeae6cd150000483cbb296d25ca2acb5b4972cbb2d6d25c80030002897
noncomputable def c494trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ecb69cbbb8ab3cbeaeef2ecf2fabbb8ab2da72eee2aceafabbb01a3abeaeac068f2fabab01a2da72eaf2eceafabbb
noncomputable def c494trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40487835) c494trll c494trlr
noncomputable def c494trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15976afacdf5664d6b5b4dd9935ad6d33455abeb37d59925ad6d376640025b4d599012d6d3766404b5b4dd9925ad6d3
noncomputable def c494trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d97369ccdf765c9a7337cd15369ccdf565cda7337cd15269ccdf3455cbeb37d59772facdf765dcbeb37d597269ccdf
noncomputable def c494trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033510755551) c494trrl c494trrr
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484179674835) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382806862194) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x369c4d39cbeb57d5397beaed6d12da01346b5a96b40968009e5c5ab880010000), (unpackWindows 8 3 5 0xcbb31564068bb2e565c68a80030000), c494t⟩
theorem c494tlll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlll.values = true := by
  decide +kernel
theorem c494tllr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tllr.values = true := by
  decide +kernel
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3499498330696) c494tlll c494tllr (by decide +kernel) c494tlll_closed c494tllr_closed
theorem c494tlrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrl.values = true := by
  decide +kernel
theorem c494tlrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrr.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96752386) c494tlrl c494tlrr (by decide +kernel) c494tlrl_closed c494tlrr_closed
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112075393) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trll.values = true := by
  decide +kernel
theorem c494trlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trlr.values = true := by
  decide +kernel
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40487835) c494trll c494trlr (by decide +kernel) c494trll_closed c494trlr_closed
theorem c494trrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrl.values = true := by
  decide +kernel
theorem c494trrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrr.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033510755551) c494trrl c494trrr (by decide +kernel) c494trrl_closed c494trrr_closed
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484179674835) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382806862194) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 17664719427
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a135889d6c1a174025852200191358358584ca7d834d616001912583585800684962275b1329f009358584ca7c934d6160019300025828000000000080000006226c20000019889b8531329f34d35858
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x6c2146020064c0000282864ca34d6227d00684d61439d464ca24d6227d0000000851808000660d6224500018025889340000000085011a174d3585220685d60d614880000226c2140401a125850e75
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114749259256968) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x19335889b2b191580258354c000025889b1b0001800024c5c000689b0931700000d6226c6d329f34d6168a4ca7d83585a29329f0096168a00644961458e801913585163a4ca7c93585a2864ca00000903
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x19328d6227dbc00066143918729f58960d358ca7d635834d631932896227dbca7d624d34d6329f58d34d358ca7d600024d6319158d358354c645660d60d5329f58024d358ca7d660d34d63
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110321147972947) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1732518529546) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xd62225889889b60d60d35824d60025835850961435834960d60d34d34d24d34024d0002626c2000080000), (unpackWindows 7 3 6 0x1a14ca7c01930064464ca000180000), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114749259256968) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110321147972947) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1732518529546) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 17664719447
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x214040000819085010063cd5955921129d595356480063c95955920018f5565564844a74d34d5921129d0093564844a74934d5920019100025628000000000080000005a0642000001968197d11129d54d35648
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x63cd5a049a8018f5568126a00645681928280000642146020064400002828018f2568126a19129535681d4644a24d5a07519128d35681d4019f35681a650001802568114019f25681a650067d55a06994000000214602
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27268587581) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29d48934d356ca75234d34d5b29d480009356c00005568191b00644d5a064aca75200934d5b0001a0642445c644a00000903000180002445d129d54d5928244a7493564a09129d34d5928244a7565564a0800002568191b
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x63d254d5958318f496556560c63d224d5958300019681a3dfc63d20095958318f48d356560c644a25681d6719128d5a0759ca75235654d5b29d49654d356ca75225654d5b29d495595356c644a55681d67
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183972052290907) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301940505678466) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x155a03568095a05a065655654d58d35624d58025655654d59525655654d54d34d34d24d34024d000260642000080000), (unpackWindows 6 3 6 0x44a7401910063c644a000180000), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27268587581) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183972052290907) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301940505678466) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 17664719487
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbcb5ada4800000008a04067b5ada488ab296b6920dbca5ada488ab2d6b69222ac812da4836f204b69200688009a28000000004000005397100000d4e5f710067a5ada48
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbc8134972019e96d25c8068d39750a00017114c08068800050a8ab204d25c8d1535b4e6501b6d6d3994d1525b4e65000cd6d38f40030134e4501b696d39940000045302
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120464001) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x379900096d333e404b5b4c068b69cbab00009a72e6c000369cb9b56640025b4cd150000483000c000a25e2acb5b497236f296d25c8067b5b497236f2d6d25c800372e2897
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b6da7337c003369c7ef34549a7337c06da69ccdf3454da7337ccf935ad6d35664d6b5b4d59925ad6d3de6404b5b4ccf925ad6d3de6496b5b4f79935ad6d3
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484180870867) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382806862194) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x369c4d394e5dada25b40268d6b52d6812d0013cb880010000), (unpackWindows 8 3 5 0x1b66de62ac80d1019e68a80030000), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120464001) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484180870867) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382806862194) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 17664735207
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c0cc33d0000cc000c4c02
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 17683943207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf433f10c3c43cf10ffc43fc0000c430c0000000f000f3000c31
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc0fce300cc00c20f0083f0200f38cc33
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 17725543207
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf083fc20c00800c2033080f310c3c40fc00000030c0000c4033d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffcfff8c033cc3f803feccff80ff3
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 17664751207
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc33dccf40310000cc0c0c4c02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 17664759227
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f30080c2c0cc3cc00c400c0000cc0033033d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 17664759247
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d00c7031ccf73cc3f33cc00000cc00f33fcc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303f30ffcf3c0cccf300ff0c2330bc02c3f4c02030bcc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 17664759327
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30020f008033d000c40c3103cf43fc000f3030c0000000f000f3000fcc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0cfcccff30ffcc30f30f3cccc3300308c03333cccc3f3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 17664759427
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf303c3c0003c003300cfc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf300ff033f0cccf3fcf4c02f0f433d3cf40c2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 17664759447
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40310cf4f3d0ff0ffc0000cc0f303ffc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf300fc0c2f3f4c02f00b033
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c507M : Machine 4 := unpackMachine4 17664775207
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33d0c008003100cc4033d033003cc00000030c0cc3033cc0
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f033083cc20030830c2cc30b3cc2
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 17693583207
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0800c203cf430020cc080031033c433c00000030c00ff00033d
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff33fcc003f030fcc0f3333cc3f0e0c038330e300ccc3f3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 17725583207
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff300cc303e0ccf8003f00308033d0c00800310000030c0033c403c2
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 17664791207
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc230cf43002cc00800310000030c0cc300033d
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cff3cc2cc3080cc20f308c033
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 17690399207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66c37550a019b07724a80005445302000cebc36d40000045302019a000142800000022810001ba88a040668009828000000004000004375100019b075e1200030130db5
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3364983afcccd95e0ebf30001786ea6ccd5261bcd73355786f35c0030002697000dba89a5daacbaf076e3355783b999aac813076e3354000120c000261ba9b
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881850379878) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc36986e0ebc37575e004c2f07260e0013ba880010000), (unpackWindows 4 3 5 0x19a66a80030000), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881850379878) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 17699999207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ece812abc500000114c080006ea2281000c04cb6f5ecc812abc5019e00264c19988009548000000004000004b75100676200254a00000002281
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf62557ee733d8955fbdc0036ea27970000996ea6ccf6265bcd77b3204ca3b8cf60000483019e0001828067cb7560a7b3a04aa3780030002797
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88363778) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4cb72dd4099012a0013ba880010000), (unpackWindows 6 3 5 0x1ecebd99019e67b00030000), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88363778) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 17703199207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1915215cc0a0000170851808019100000c0a31f4c00092d44c7d900024f2d00018025485140000002146026db6400003c540000000085010000215c21404019100025430000000000080000005215c2006db4c00001405f6d300001d25
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1131f0093db676db6c000f6d9df6db0003db6731f6c001d6d3c0006857091170000095215c6c644c25485f5f191300000240df6db0000137644c7c02544e19f6db0001594e31f6c00094cf9b6db0001594e44c7c024b6538000600009117
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482526690808638) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x95215215c02540002615c2000080000), (unpackWindows 8 3 6 0x44c7cc7db7db6db6db00644644c000180000), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482526690808638) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 17722399207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19b07fe4a9b2c8130bbe00015114c08066800050a019b0ed542800076a2281000c04c3ad406680098280000000040000043b510000000008a040000045302
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd9260fcff3364985f3fc00376a269700009876a6ccd5261ddd76ab604c1fd8cd500004836cb204c2f78cd92617fe63354983ffb80030002697
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27584887114) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x261d4c2f0ed4098260f0013da880010000), (unpackWindows 5 3 5 0x19b2019a66a80030000), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27584887114) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 17725599207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19b0ccd428000004530200013114c08066800050a00000008a040006662281000000004000004333100019a00260a00030130cb5
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcd52615def0000986666ccd52619bcf3354983f77c00300026976ab604c2b59aab81307e63354000120c0036662697
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1833281194686) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x98661998130001399880010000), (unpackWindows 4 3 5 0x19a66a80030000), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1833281194686) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 17731847327
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c020ffc430020f3c40c310c3c433f103f300ccc00f300f00000000300003300031
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f30fccc0f3333cccff330cccc033330cc03ce0fc0800c203f38cf33
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 17731847387
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3000cc03030cfc000030030c33300cf0030300cc0000000c00030c00c3c0
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc430020f3c430f1033c433f10fcc43c310ccc4003100f300fcc0c0c400f1
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc03300f3800ce033380fce0cc38300e0f03800c20cc083f0200f083f0e
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc003f30fcccff3030fccf33303ccc333330cc033303cccccf3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 17731847487
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcf1300bc0200c703100000fcc3f0cf1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03300ff03fcf38fce330bcc20f3bfce
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 17731847527
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf30f3c00cf0003cc00f3033c00f000cc03330000c000000c00030300c3c0
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f310c3c40f310ccc733310fcc43031cc0c70cfcc03f00cfc000c40331
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc3800cecc03833c2ccf0b330e0f30b30c20330800c20c00b30020c30b3cc2
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff333fc0f3f00cfcc33f33cfcc033000fc03ce03338ccce30f38c03f
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 17735095207
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3331c3c4031c0c4c310c0330000030003000f00
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd30080cdc3343cdc03430dcfc4ff1003730d
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce3f08c0e030b0c23308f0e
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffcfcc03fc0cf333c3cf03f
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 17735175207
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703d33c73f13fc433d
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f0e033b0ce3308fc23c080c2c308c0e
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fc3cf3f33f3b033cccc03f
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 17747847207
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc083ff10c0083c02030c430f1000000f00000c43cf1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30fcccff3000fccc3300f380fce300cccf33
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 17751095207
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc403100030003003031
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030830d3fc400dc03730d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3f08c0e3c3b0ce
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fcccf0f3cfcf03f
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 17751175207
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4cc000000c0c300031
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030833d3fc403dc0f733d
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3f08c0e3c3b0ce
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fcccf0f3cfcf03f
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 17757447207
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383f020030803c2033c43ff10000000310c3c43002
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc003f030fc00ff03cccc3f300f380fce300cccff3
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 17763847227
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f0ffb0c2330b3fe300b03133c4ccc000300c00c40c2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 17763847287
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcff8cc20ffb0330308cf130080310000cccc0c70c2
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 17763847327
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c020ffc430020f3c400310c3c433f10cf3030cc0f330030c000000c0003c303fcc
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f30fccc0f3333cccff330cccc033330cc03fe0fc0800c203ff8cf33
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 17763847387
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cff0330ffb3fe00ff0c230080c2c0c4000333003133c4cc2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 17763847487
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0cc03f3ff80c20ffbffe3008cf1f3c7cfc0000cfc00c7c02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 17763847567
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03083fec0cccf10000cfc00c4c02
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 17779847227
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x85014ca800009691064ca0094607461328025181d0a81a00001e240000000000802069e000002000000095e3506132a02578d438
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64c00002828000000214602000023505180864ca5e350d810064c00095ca60393000257292a068000235e584ca5e350d81
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1580532993) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4ca80008d39a936132578ca524ca7400094578a80e0095e34e0064e350d60a936138d43582a0001802578d3801932578ca52
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x613280257763d84d85e351337193280257763ca80e00009337393280000240c0006000093170001978d44c5c64d85e351337
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110818746173699) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 566879848499722) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x2578c02575e3500009000080000), (unpackWindows 12 3 6 0x4ca80a81a6136064d84d84e03930064ca80e6132864ca000180000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1580532993) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110818746173699) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 566879848499722) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 17779847267
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68800050a00000114c08000764530201a29bb2aa400057b228101a20026aa4068b2ecaa93455765d9a0d155d8fd64345404dd9a000032bd9180000000040000026bd918345404bf5900000002281
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404d73dcd155d95cf7000c000a25e2acb2ec7d63454000120c00357b28978ab20025f58068a6bd54a01a2caf55280030135ec68ab49bb2efa2ad32ecbbe000d7657b1a2aca6ec7d6
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382901582782) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a9af6ecb8137bb2a04d6bd932ec4dd800240010000), (unpackWindows 4 3 5 0x1a268a80030000), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382901582782) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 17779847287
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x178541405329e25784c78000000002140584ca00945e6c000000000080000002578541819328025179b1329e00075e6c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29e6c000074980000854146020064c00002829e79b000006020064c00095ca464ca5e130f7961329784c3de4000000214602
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 536127882811161) c534tll c534tlr
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x6132802576e1ca79e00001b771932802576e1d84d85e13133f0001978544c5c64d85e13133f4ca7800096d1c64ca0000090329e78025785b9e6c6000009030064c95e12949361384c3d82a4d84c95e128c800060095e14e4ca6c00094578000600009317
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1733099247658) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x95e10095d78545e1300009000080000), (unpackWindows 11 3 6 0xa79e4ca79e79b6136064d84d84c01936132864ca000180000), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 536127882811161) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1733099247658) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 17779847347
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114c080006605302019e00266a4067a5b69a9019f66da6a4cf536cdb5400000008a040005a7981800000000400000267981833d404b6d500004f30281
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d404ceb9ccf536d3ae733d4000120c0030002797000d3cc1e5deaa80096ce7aaa96d9b38067a679542000c04cf2f800336d3cbe019f69e5509eaad9b66ce
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070986) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4f299e6cdb25b66da604ce79836cd025a00240010000), (unpackWindows 4 3 5 0x19e67a80030000), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070986) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 17779847367
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0800c20330833020ffc430020fc0830f1000c40f3130f30000003f00c0cc33f3033f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff000fcc3f333fcc0f3f300cc0ffecfff803fecc0fb30feccff8c0f3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 17779847467
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330833c20c3c4300200308cffc000c4c0fc000000fc030ff00f31
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffccffb3ffecc0fb30fe00ff8c033
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 17779847487
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36dda6bd6ec8ab600677736dd8019ddc8ab69af5bb15b6812fddc0000000040000026bd918345404bf771bb6812fddc
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56ee0003298000764530201a2000142b7bb800030200015ec8a077bb8009a9901a20026aa40000045302
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3454000120dbbd8135ededdcc000120f6db80097d6000c04d7b18068a6bd54a8aae0025f595bd8135ede
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eda04d6fdcd150135bf756da04d6fdd5bd8000be7000d5eca25e2ad8009bbfdb760026efdbbd8000be7
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316759) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757523110) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x135e8135af6400240010000), (unpackWindows 11 3 5 0xdded5bdedbb8ab7bddc068b76d56da68a80030000), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316759) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757523110) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 17779847547
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2033083ff10c3c433f10c008cffc000c4c0fc000000fc030ff00f31
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0f3f300cc003f303ff33fe03ffb30fe0ff0b303e00ffb3ffe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 17779847567
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330833c20c3c4300200308cffc000c4c0fc000000fc030ff00f31
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffccffb3ffecc0fb30fe00ff8c033
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 17783095207
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4031c0c4c310c0330000030003000f00
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cd3008f0203370cd3fc400dc0343cd
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33f83fe30f8f3e0f0b3c23f080fe
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcccf0f3cfcc33f
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 17783175207
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c20ff73fd300b33d03f4ff10fc73f10cf70fd
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffec3f8cfe0ff8c3e3cfb3c233083c23f080fe
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcccf0f3cfcc33f
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 17789447207
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff0330ff8ffe0fccc3e03083c20fc400000c4cf13008cfe
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 17859847247
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff33ccccec0cc03fc308c020308031000300cc0c4cc2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 17859847447
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c230c4c020308031000003cc0f3031
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0fff033033b0ce3338cf3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 17863055207
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff33ccccec0cc03fc308c02030b0310000031c034cc2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 17863095207
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff333b03333cf00d30080310000c0000340c2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 17863135207
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b03d300b0310000c0000c403d
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf33308ccec0cc03f
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 17863175207
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313300fc000000c0c300031
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3fd3008f020cf733dcfc403dc0f70fd
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccccce3f3b0333c380ce3308fc2303b0ce
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ff00ff03f33cf3f33fcc33f
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 17875847227
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3300c0c303c00000300030000c
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308c02c0c4331ccc4f02
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf333c3ccfce3038f0e333b033
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 17875847327
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330cf383fce0c3383f02003083cce0f00800310c008030c000000c0003c303302
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fccff30ffcc0c3f30fccccf30f3ccc0f330ccccf330c3cc33f3
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 17875847347
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330cf383fce0c3383f02003083cce0f0080c310c0080f0c00000030c000c43302
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fccff30ffcc0c3f30fccccf30f3ccc0f330ccccf330c3cc33f3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 17875847367
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c7031000830c000000cc03330c
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0e3c38cc23c080c2c308fc2
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0f333cf33300cf0330ccc0f3
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 17875847447
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33800c20c3383c020ffc430020fc083cf1030c430f103cf0000003c00033c000c433f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff030fc03ff0ffccc3f333fcc003f0c3cccc3333ccc3fce0cf380fce300cc3cf3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 17875847547
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00800f1033c4300200cf00f3c00000003c030f00031
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0cc383f0e0c338300e0fc0800c200f083c0e
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3303cc30f3333ccc3330ff38c033330cccf33
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc0cff00ffc003f0cfcccff30ffcc0c3f
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 17875847567
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3f08c0ec308f020308cc2c0c733c00c703c000003c0cf0c02
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccff03f0cff0ff3fcccf3cfcf3333f3b033c3cc03f
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 17879095207
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc403100030003003031
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2030b0c23308c02c03430dcc34f02
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3cccce3c380cec338fce
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 17879175207
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4cc000000c0c300031
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2030b0c23308c02c0f433dccf4f02
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3cccce3c380cec338fce
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 17891847227
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc230c7c31300bc0c00030003030031
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff00fc3ff3ffccf333fbcfec0cfcf3
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 17891847247
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fb0c2330bcc2c0c4c020003c0c00c40c2
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc03fc0cccf3f3cf03f
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17891847287
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff00fccf3f3cc3fff3f80c233f80310003c0c300b033
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17891847327
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff33fb03333cc0313008c0c000000cf0300c2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 17891847387
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80c233f8c020003c0c00c7c02
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f33cfcf300ffc3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 17891847447
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cc03f33f8c0203080310003c3cf0c7cfe
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 17891847467
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cc03f33fbc0203080310003c3c300bcfe
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 17891847567
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc03f30080c20003c3c00c4cfe
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17895055207
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23037c0d3008c31000300000c7c31
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff00fc3ff3ffccf333fbcfec0cfcf3
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 17895135207
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf300fccfe30080c230f4000f000031f0f7cfe
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 17907847227
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff33fb03333cc03130080cc000000c0f300c2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 17907847267
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x600025d7a30000018000964c7800644a01931931e0019128c64c64c7800644a31930f79b0019128000075e6c000000000000080000000193158521800644a01930f79b0019128000064c78
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x644a6c000001d260000005614851808000000964c546020001910000002828000645931931529000000315852140400000002593151900019100064c54a4000000000214602
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 34049) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x644a7800000197619129b00064c3d58644a6d931930f560001a30000097578000018c64c5614619129e00064c64f8644a7993193193e0000060193158518000645931584a4a
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x19128c64c55b8700000600964c455c019128000025b6700644a0193156e1c00064400002572b00644a000000240c000018000009117000006315852445c00001800095e347
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 113799453628790) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 110226050533938) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 6 0x64c56131931901931900025900001931931501931531585264c64c00964c00064c000009000002000000), (unpackWindows 4 4 6 0x19100644a000006000000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 34049) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 3) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 113799453628790) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 3) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 110226050533938) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 17907847327
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe0cff800c20f0083f020c3f80031030c403cc000000f0003f303002
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0ffcc003f030fc3cf330fcccf33300cccc330c3cccff3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 17907847347
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x96dc5464644c0096dc840000000021404000055f4850119129b70f7190644c0006dc64000000000080000007157d21819128f70f719000060096dc84
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x19b7157d18019100000a0a44c6400006c9800063dc55f46000000085180800007d2146020064406dc54c4019125b7153144c640000180800006dc54602
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1724177126697) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x180002445c01910096cc72319180000240c644a000009030068400096d79132100025b5e44a65c3dc3d59129901b70f5644a6496dc3d5801910006cc72
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x19129b71565fc644c0000196f19130000965bc644a3dc5597f0001806dc455c000625b7115744c6400095c6c01910002572b000180257851c644c0095e167
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27211895063) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1724183464522) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x7157c96dc01b71c3dc0096c001b6dc54f71555f49b70f3dc3c0009000080000), (unpackWindows 6 3 6 0x44c64019119130644a000180000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1724177126697) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27211895063) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1724183464522) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 17907847367
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3ff33cf03303cc3f333f8302030803100003cc3008ffe
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 17907847547
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff03333f8ffe33cc3c230080c200c400003f03fc0fc4c3e
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 17907847567
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ffc0cccfe3ff8cf30f08c0203083fc00000fc00c4c3e
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 17911095207
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c0c4c310fc73003c00c0000030000c00031
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f08f02030b0c20f373cdc0340cdc334c02
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccc3fecff8ffe03fb0fe3f08c3e3cf8cfe
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f33cf3f33fcc33f
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 17911175207
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2cff4c023c080fdc3f433dcfc4ff1ccf43fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffb03333f83fecff8f3e03f8fc20f0b3c230fb0fe
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3f3c3cccf33fcc33f
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 17987847327
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce300c03100030000030c31
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 17991095207
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce300cc31000300000c400d
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 17991183207
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c31000300000c7c31
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083fdcff40fdffc403dc0f70fd
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ffce300c3ce0338ccef338fce
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18003847207
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4ccc0000c4303100c00c30000000c00033000c0c0
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f00c3303000fc0cce0ccc400c2003383003
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 18007047227
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc7031cc3003130c40c0c3003000003000cc0300c
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0ff0ce300ccc2030b0c20338f03
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18007047247
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114c08000679530234ec2cf2ae6ce98002ca101a6000b2c753b0b3cab99da0000162753b000286400000008a04d36000010000000000401d34000010034ec000a1900000b3ca99
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a60166dce7a98059b7334f42cf275e76700009af000c2cf275f53d0b3c9d701a6000182e7a9e795d5ab3a6000100e7670059e4ed4ec002dd080030059e4e01a79e575680030002997
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 909190936386) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167801640010000), (unpackWindows 10 3 5 0x353d1a7ad4ec69da7a9d9d301a73b380030000), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 909190936386) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18007047267
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031cc3003130c700cc30000ccc00000c000300030030c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccc33c0c0c300fcc03c3380033308302030b0c20338303
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c585M : Machine 4 := unpackMachine4 18007047287
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333130c433100c430ccc3303100300c0c3003000003000cc0300c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f330cf03030c03f300f0ce000ccc2030b0c20338303
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 18007047347
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc033cc40c20338f03
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 18007047367
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c4331c0300c0c3003000003000cc0330c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fcf03330f03f300f0cec00ccc2030b0c2033b303
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 18007047387
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc033cc40c20338f03
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 18007047447
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d9e0001224d1b56ac7e400000008a04d1b012c7e400000000400d150000100346c0009f90d1b26ac7e4
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a29ab3366367d6b5ab101a204b33663678135ab10000ccea6640688002ca98d9e0026ac6367a6b5ab1
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 11774361) c589tll c589tlr
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a35666dac0688059b6b01a29666dac0030b3a8cf01a2000142c0030002897000cccea33c0032599d46346d5ad58f80030059d46346c04d58f8000004530200019d4cc08d1b000963e346c9ad58f80035599d46
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28142390489) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x199d0b3aab32966402cd6b54d6a04d6b5626ac025800240010000), (unpackWindows 4 3 5 0x346c03440030000), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 11774361) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28142390489) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 18007047467
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031ccf003130c703cc30003ccc00000c000300030033c
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccc33c0f0c300fcc03c33b0033308f02030b0c2033b303
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 18007047487
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc703cccf33000003000c300031
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfccc300ff03fc338c03c308cc20338f03
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 18007047547
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4331c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf03330cfc303383ce33c4ff10308c03
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 18007047567
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc703cccf33000003000c300031
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfccc300ff03fc338c03c308cc20338f03
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 18007047587
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c733c00c70c00003000cc0303c
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc033cc40c20338f03
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 18010247247
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20338c0300c4c3100030000030302
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 18010247327
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20338c0300c4c3100030000030302
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 18010247447
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c20338c0300c4c31000300000f0302
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 18013447247
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c00c703103030c00003000cc0300c
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0c2330bcc2fcc40f10cc73313cc40c2
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03f338c03033b0ce333bc03
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccfcf3ffcfcc3ff30c03fc0fc33f
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 18013447447
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x90057a6834540009f70d1501347dc345494d1f70d1c0129a3000000000400d150000100347000268c0d1c2529a30
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a9e94a53462a780094d18a9e04a53440000af4bc900000008a062a7800048901a2000aea400052f4bc9
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2456386152) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68800050b345494a58f80030057d46000c9a5f518d15000963e01a294d2f84000004530200017a5cc08d15012963e
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4bd237c068a697553000c2bd237c068a52cc2b00002bea46c00052fa91b01a204b30ac0688057553
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316759) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28052769761) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9a5c02bd2f415e894d009a2529025200240010000), (unpackWindows 4 3 5 0x1a268a80030000), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2456386152) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316759) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28052769761) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 18019847327
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203f8c03303003100030000030c31
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 18023183207
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23ff7ffdf3f40fd33f43fd30f7c310fc4031000300030c7c3d
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc0300ffcfe03f8cfe300fc3f
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 18035847227
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d35533ba3855a02ced140d350b3ba3874d42cee8e0d35533ba3855a000010200000b3ba1800000000400d35000010074d40000400000533ba18
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14e98002ca901a79dd32a4000000228100019dd0a040698002ca974d40166db0d356e99b6c9aac000a1926ab677486434d40166db1d356e99b6c
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471113573456) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d35010d75a34d5b435d680036e99dce9a9dba67738d35010d75a0001ba14c080030059dce9aac0021b066ab67686c100000114c0a6a70059dce
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a74ced54e6a700089b79a9d9da26dc0698b3b55353a6000148d4e98b3b52301a6000142c0030002997000d9dd265d4e9d33b523
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007206254426) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1437177695401) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x533b1677ba6402ce774ced000200010000), (unpackWindows 8 3 5 0x9aaca74c069cd4e74d469a80030000), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471113573456) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007206254426) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1437177695401) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 18035847267
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e000aa8406789aaaa133d0d556570000000228100015bc0a04cf4004d54833d0d5355200000ab781800000000400cf400001000000aade060cf4005595c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e2add10c067aab7443019e000102c0030002797000d5bc1e5de8900026d67a2426a9b580030055bbe00000114c080005e05302000cd556ef9e8929aa6d6
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27826760353) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xaadc55bb55500ab5bc1aa6804d535426a80010000), (unpackWindows 4 3 5 0x19e67a00030000), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27826760353) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 18035847287
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350a9d5500cd40a75540835029d55000000a7571800000000400cd40000100835000004000002a75718
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x441a000a6840004eae281019a000a6860d455538543350014e1520d400538543351554e1500000002281
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2255976092992) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a000102c0035553ab66a21554ead80030053ab6441b3aaa684000004530200015714c09a880053ab6
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a213aa9b3c066aa7543b6a200009b3d106aa7542b000c0009a5c0034eae697441a29d50ac0668a7543b
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169975936011) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27597121953) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x54ea29d6aa980539d5d3aa80010000), (unpackWindows 7 3 5 0xd44110680cd835066a00030000), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2255976092992) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169975936011) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27597121953) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 18035847347
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03f03f8c030cc4f310308f03
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 18035847367
noncomputable def c606tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe7182dfd1200000b7f918e7192afd1239c6000040800000000400d150000100b45400004000004abf918
noncomputable def c606tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb455f9571f23c6000276c3455f9571f0d1e0b7f9588f19bfc9d50d1e4abf958b4792afe562d1e0b7f958
noncomputable def c606tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2458424125268) c606tlll c606tllr
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a32ae38a800000453020001f914c08068eff2af101a35fcabc7968d7f2af1e5a3bfcabc63ce57e8db1e5a2000b6a63ce0008db10001bfc8a06d15005bc7c00000008a0400057f228101a2000b6a63ce6fe8db1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 898990718076) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc000a25ed1e7d1bb7201a2000142ed1e011bb728f2c016ff18d1e011bb723479f46edca3cb7e55fc6b479f93b8c80037e55fc6b478013b8c80688b78e2ae5a22de38a8d1e004ee323479f93b8c8003005bfc6
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8f2dbfa23be3cb00088ef8f2d5fa23bcd1e005b6633479f95598ed1e7e55663b478016d98c068cabf54b8f395fc98ee3ce6ff263be5a22dfd48c0036ff2897e5a2000148f968cabf5238f3800098ec0688b7f54b
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 897525911) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3945140031018) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x2dfe55f805bfcabbfcabf96fe8afd000200010000), (unpackWindows 8 3 5 0x8f3968f0d1e4796e5a203440030000), c606t⟩
theorem c606tlll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlll.values = true := by
  decide +kernel
theorem c606tllr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tllr.values = true := by
  decide +kernel
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2458424125268) c606tlll c606tllr (by decide +kernel) c606tlll_closed c606tllr_closed
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 898990718076) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 897525911) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3945140031018) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 18035847387
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03f03f8c030cc4f310308f03
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 18035847467
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0cf0c003f003f80cc2cc0f8300303cc400310c0c403c000000c000303f000c2
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 18035847487
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x177b8ab9bcc33502ae5711a858ab9bcc42ee2ae6f326d4000010000000000400cd400001008b5000004000000ab9718
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65c53025cda000aa86f368002aa100000114c080668002aa133500156390000000228100015cb8a051168002aa1
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262978431948) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30002697445a000102d736800040bbcda000102ef798055cb66a2201572d90b98055cb65de601572d8066800040b
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b80559e76a16015679d0bb80559e75dee015679d77980026d7019a2ae50eda8880026d742e60009b5ef7980026d7
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 896722583) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805657782) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xab900ab5cb80010000), (unpackWindows 15 3 5 0x17bdd77ba177bde6bbcd0b9b511bcdab9b511680cd6a1666a00030000), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262978431948) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 896722583) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805657782) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 18035847547
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31ccf30fccff03c0cf033000003000c30303c
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0ccc33f0c0fe0ff8ff13cc4cf10308c03
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 18035847587
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc00c703cccf30fcc3003c00003000cc033c0
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03f03f8c030cc4f310308f03
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 18039063207
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100343f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b0c2330bcc23f37fcdc3343cdcf340c2
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3fe3ffbffe33fbcfeff080fec3f83fe
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 18039071207
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3f80c23f37fcd0f0bff10fc4ff130c4000c000031f0c43cd
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc03f00cffe0ffb3fefff8c3f
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 18039079207
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10f343f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c308cc23f37fcd030bcc2
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffe300fc030ffb3fec3f8cfef3f8ffe
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 18039143207
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3083c23ff7cfd0ff7ffdf0f7c310fc4031000300030c4cfd
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc0333fbcfef00fc3f
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 18039151207
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f80c23ff7ffd0f0bc310fc4031000300030c43fd
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc033ffbffef00fc3f
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 18039159207
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf080fe3ff7ffd030bc310fc4031000300030c43fd
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc03f3f8c0300fc0ff
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 18039183207
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf080fe3ff7ffd030bc310fc4031000300030c43fd
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc03f3f8c0300fc0ff
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 18039191207
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe0f0bffd03080fe0ff7c310fc4031000300030c4ffd
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc033ffbffef00fc3f
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 18039199207
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcb62014eeb80030053bae32e2014eeb80000045302365a29deb173968a77ac500013bbcc09b1580029a10196000a68571580029a100000008a04000000010032d000004022b40000100000029dde640658a77ac5
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce5a014e37c06580538df365a014e37cd9c8a776d7cb62000973c06c8a776d7ce7229ddb5c0030a775bf36733bd72df39ccef5cb7000d3bd72bd715800040b6c56000102c003000259701b33bd72dccb880025cf
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27246199819) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x14ee014c0010000), (unpackWindows 12 3 5 0xce726ce406ce5b132e39cb4d96b62b5c56032c0030000), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27246199819) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 18042247207
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe03f8cfef3fbc310308031000300030c43c2
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f300fc0300fc0ff
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 18045447327
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4ccc0003300ccc00c00c30000000c00033000c0c0
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c030cc0c03c3003f80cfe0f0c43331003083003
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 18304751427
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 18304775427
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00000c003c00cc0
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc0300f433d0308f03
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 18304783427
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd30f43f100f7c3d00c4c3cf0f3c000000c0000f00f1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc03f00c0c23ff7ffd0f08c3f
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 18304799427
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf0f000000c000c00cc0
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcf030cf40c2300c0c3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 18323847447
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0303383ce300ccc3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 18327047447
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc4f3133c4031000003c0cf0c31
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0303383ce300ccc3
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 18330247447
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08f3133c4ff10cf0031000030000f0c31
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3c33f0c03f3c0c0c303383ce300ccc3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 18333447447
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23cc4cf13fc4031000003c0cf0c31
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf030f38c030c0ccc3
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 18355847447
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c43313cc433c00003c000f0031
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc0303080fe0ff8f03
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 18365447447
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f0cfc300fcf0303f83fe300ccc3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 18304655467
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c400d0000c0000f0c02
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 18304663467
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c400d0000c0000f0c02
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 18304671467
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0308003c00c00d000803c0000c0000c4c02
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 18304679467
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c400d0000c0000f0c02
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 18304695467
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c400d0000c0000f0c02
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 18304703467
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c400d0000c0000f0c02
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 18304711467
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0308003c00c00d000803c0000c0000c4c02
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 18304719467
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c2000f00300c400d0000c0000f0c02
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 18304735467
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 18304751467
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 18304759467
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 18304775467
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0cc3000cc00f30000c0000003000cc00030c0
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf40031300f0033c30cf00331
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030f30b3cc23000f30c2cc00800c20c3080cc2
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cff3cc30c30f30c30f30c003f
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 18304783467
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3c00c403c0000c00f000c3c
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fd00f4c3df0f4cfd
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c645tll c645tlr
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f300fc030f08c02f0080c2c00cc3f
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 18304791467
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2c00cc0300c403d0000c0000f0c02
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 18304799467
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f43002000c40c31000f43300000f03c0000000300000c000c3c
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0cc0c00c33030ccc030f00cc0030cc0800c20c00cc303
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 18304647527
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330c0310cc403c00000c00cf00c2
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 18304655547
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f10334c3c000003c00c40c2
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 18304663547
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c3c2300c03f03340f10034c3c000003c00c40c2
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 18304679547
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f10334c3c000003c00c40c2
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 18304695547
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f0803103c40cd30f033c000030000f0f3c
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc3f00cf03fc0c03f
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 18304703547
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f0833103c40cd0cf0f3c000003c30f0031
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc3f00cf03fc0c03f
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 18304711547
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c203c40cd0c0833c3cf003c000030030f0031
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc03f30fc33f030ccc3f00cf03fc0fcc3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 18304719547
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2300c0f103340c20cf0f3c000003c30f0031
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc30c0cf03fc0c03f
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 18304735547
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f103f4c3c000003c00c40c2
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 18304759547
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f103f4c3c000003c00c40c2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 18304775547
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0f3cfcf03fc30f3c3c00003c000f033c
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd0fc40fd00c433103c4cfd
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc33f0ffc33c0ff030f08c03f00ccc3
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 18304783547
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403103c4c3c000003cf0f03f1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc030f08c0300fc0ff
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 18304791547
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f103f4c3c000003c00c40c2
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 18304799547
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310cf0f3cfcf0c3c000030000f3c3c
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cc03f00c0c203f4cfdf3f43c2
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcfc3330fcc30f0ffc3
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 18304647587
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0c0c3330c031030803c00003000cf0c03
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 18387943207
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4ff100f4c31000030000c4f31
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0303383ce300ccc3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 18419943207
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4c3100003c000c4331
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc0303080fe0ff8f03
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 18387951207
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f020cf403dc0f733d30c4031c0c730000003003c00f31
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff0c3330f03fcc0f003300c0cec308cc2c338f03
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 18368775207
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330c03d0cf403100000c00cc40c2
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 18368783207
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403d30f40f100000310fc7c3d
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc030f08c0300fc0ff
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 18368799207
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0c0c3330c33d0308331000003100f4c03
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 18467975207
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc40c00000c003c00cc0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc300fcc03030803e0cf8f03
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 18467983207
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7c3d03f7cfd00f40f10fc7c000000c0000c4c3d
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc03f00cc3e0f0803ef0f8c3f
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 18483847207
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330c0c200f803100000c00cc433e
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 18487095207
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83c200f8c3e03c40cd000030000c40c2
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc3f00cf03fc0c03f
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 18487175207
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf08003e033f400c20330800f1033c400310000003c003cc400fd
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0c0fc0f3f0fcfc33c33cf0c300303cf83f3e3c00c003f
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 18643855207
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc4303133300c0c03c300fcc030c00fc0000c00f00000000c00033000f300
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc3c330333830330cccc330d00308300d0f0c433310f03400ce
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 18682255207
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f83c2f0340c203f8c31f0c7c00000300000c4c0d
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 18624695227
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c000030c0d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 18624695247
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c000030c0d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 18624695267
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00080c200cc0310037c000000c000030c0d
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 18624695287
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fcc0d030803300300310000c00f00000d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 18624695327
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c000030c0d
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 18624695347
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c000030c0d
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 18624695367
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00080c200cc0310037c000000c000030c0d
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 18624695387
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fcc0d030803300300310000c00f00000d
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 18624695427
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d0308c3300f00310000c00f00000d
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 18624695467
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f00308300d0c008c03300034003c000c730000000030003c000c00d
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 18624695487
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c0000f0c0d
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 18624695527
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3c00f3c3c33f3cc00f03f000003c000303fc0
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fccf0d0308331fff00313034c33
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 18624695547
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0340313cf3f3c03c7c3c00f0c3cfc00000f000300f30033c
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc33f3cfc03f33cfcf330fcf3330cfc3303080cd3337ccd0f0bf33
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 18624695567
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c0000f0c0d
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 18624695587
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200c4c0df034c3c0003c0000f3c3c
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0cc0f300ffc3f
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 18624703207
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc00d0003c0000c4c0d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 18627911207
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e30ccc0d0003c0000c40c2
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 18643911207
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e30ccc0d0003c0000c40c2
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 18647111207
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e30ccc0d0003c0000c40c2
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 18682311207
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30ccc0d0003c0000c40c2
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 18679143207
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfe30cc0c23ff7ffd33fbcfdf0f4cfdf0c4000f00003130f43fd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 18682343207
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0f08cfef3f8c3df0f40310003c00f0c40c2
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 18685543207
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f40c233fbc310003c0000c4c3d
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc03ff0ffcff
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 18624775227
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c230cc0cc0003c000030031
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 18624775287
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c000330c3d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 18624775327
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0030c0cf033f000003c000c03cc0
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ccccf300fc0c200c4c3d3cf4c33
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 18624775347
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7f0c0333cc00003c00fc03c0c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf300fcc3330f4f3d0308f33
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 18624775387
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40313333ccc0cc7f0cf303c0c0300000f003f0033000cc
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf300ffc3ffccc3333cccc33fcf40c2f0cccf3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 18624775427
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c230cc0fc0003c0030f0031
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 18624775447
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230cc0310003c0003f0c3d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 18624775487
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cc0c230cc03f30f7cfc00c40fc0003c0033f3c3d
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 18624775527
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f03c0ff03f000003c00f303c3c
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fccf3d0308331fff003130f4c33
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18624775547
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f03c0ff03f000003c00f303c3c
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4f3dfcf4cfd0fc4c3dfff00310cc7c3d
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c708tll c708tlr
noncomputable def c708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf330cfc33fff40c20f08f33
noncomputable def c708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trl.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trr.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 18624775587
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc200c4c3df0f4cfc0003c0003f3cfc
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f300fccff
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 18624783207
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc330f08c3300fc0ff
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 18643991207
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f4fcc0000c40c3100c00f30000000f0003f000f0c0
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f0cc3333000fc0cce0ccf400c2003383033
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 18679191207
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe0f0bffd03080fe0ff4c3df0f40310003c000fc4ffd
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 18682391207
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe03f8cfef3fbc3d03080310003c0030f43c2
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 18624799207
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fc03f30fc0ff30cfc3d03080310003c0030f7c33
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 18691847547
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2ffc40c20fc4cf1f3c4ff100c43fccff00fc000303cc3f3c31
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0ccfcef3383ceff38c3f
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 18695095207
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c23338c33f0c400d0000c0000c700d
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 18707847247
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c2330b0f1f0c40f1030bf0c00c730c000030c3c33031
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30fcccef338fc20f0b3c2ff08c33
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 18707847267
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce30cfc31000030c00c40c2
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 18707847327
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c400313c0c4030c000000c0003c30fc31
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 18707847347
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c4f031030c40f0c00000030c000c4fc31
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 18707847367
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c4f031030c40f0c000000f0000c300031
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f13cfc43cf13fcc430f13c3c4fcf1
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c721tll c721tlr
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f33000fc33330f0cc033303ccc3fce0cf380fce0f3380c020030830ce00f383033
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 18707847387
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c4fcf10fcc433313ccc4ff31030c400313c0c4030c00000030003c30fc31
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f0cccc0c330f0cc3f330ff383cce0cf3830ce3ffc400c2033383033
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c723M : Machine 4 := unpackMachine4 18707847447
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f13cfc430f13f0c4ff310f3c400313c0c4033c000000f0003cf00c31
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0c0cc3c330fccc03ce03f3830ce3ffc400c20f3383fce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18707847467
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcccec308cc230cf031f0c733c000033c00c40c2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18711055207
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c3cc003f0c33800c20330830333c034f03100cc400c000003c000000c4030d
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18711095207
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4030d3c3c4fcf13cfc4fc313ccc40031000000c003c0c4ff31
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18711135207
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308cce30cfc310000cc000c433d
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 18717455207
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00cfc30ce0c0cc30f33c0c4f00d00003c000000c400c2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 18717535207
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf330cccf300fcccef0f40c2f0c4000f00003130f7cce
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 18723847327
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c233f8c33f030031000000c3033c31
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 18739847227
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c233f8c330f30031000000c0333c31
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 18739847287
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b031f0c40c23f33fcc00003cccf30031
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ff30cfc33f308cfef3f803f
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 18739847327
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40c313f0c4ff3103f300031000000f0000f30f031
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f0cc3f33000fc3ffe0030830fe0f3f83033
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 18739847467
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfe30cfc3100003fc00c40c2
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 18739847487
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cfcfe30cc03f0308031f0c4ffc00003fcfff0cfe
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 18739847567
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6602d6ef26d9e6f9bb4000c02d6ef20d980b5bbc9b675be6ed000866f9bb40000000040000856f9bb483675be6ed20d9e6f9bb4
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x41b7cdf3380005f37842041a5adf339b3696b7cce00005ade069b378005aa633d60000a04000000228100000114c080678005aae
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2676972585601) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6602d5b7db3680059d7002002d5b7e0d980b56df9b660001e5c00300027976cde000120c067800058b83660001e5c10680059d7
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36df379e7041a5ade79db3696b79e7041b7cde79e0d9e6f96df83675be5b7e6d9d6f96df00219be5b7e6d9e6f96df
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238682847) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870155447502) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf35be6f9b96b7016a00140010000), (unpackWindows 9 3 5 0x4db383660041b3780cf6cda08340030000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2676972585601) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238682847) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870155447502) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 18743095207
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34ff313cfc4fff13c0c40c31000000f00000c4fc31
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f0cc3f33000fc3ffe0030830fe0f3f83033
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 18746247207
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffe03083c20000031f0c4cfe
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 18749447207
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03ff0ffcff30cccfef3fbc310000031030bc33
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 18944679247
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c3cc003f000cc00c203308303300034003100cc400cc0000000c000f3000cd
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18944711247
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34002003430d03343cc00c43c000000c00330331
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf30fccff30cccf33030803330cc0f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18944719247
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3433100343cc00000c00330031
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf300fc333030803330ccf33
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18944751247
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf703100f70cc0000cc00330031
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccc230080c2c30b033
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 18944775247
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40cc00000c00f003cc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330ff40c230cccf3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 18944799247
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0cc403d0cf43cc00003c00330031
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fccff300fc0f30308c333ccccf3
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 18954247267
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3031ff30031cf33ccc0f30fccc3333c003330c000000c00f00ccc
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce0c3b30e003bcc20f0b00ec308302030bf31ccc4f310008cc2
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f3cc3f303ccf33fccccf3f0cc03330cc3ce333bccecf38333
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc33fccfcc3f00ff03ff0fff3f
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 18957447267
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30031cf33ccc0f30fccc3333c003330c000000c00f00ccc
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33b0ce0c3800ec03b30e33080c2c308f310cc7331fcc7cc2
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff333cff3303cfcf30cccc33f0cf3cef3383ce00ccf33
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc33fccfcc3f00ff03ff0fff3f
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 18970247267
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3830e000830203083cc00c43c000000c00330331
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf30fccff30cccf330f3803330cc0f3
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 18973447267
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3833103083cc00000c00330031
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf300fc333033803330ccf33
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 18995847267
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e00c433103080cc00000c00f003cc
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303f83fe30cccf3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 19005447267
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc40c200f83cc00003c00330031
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fccff300fc0f30ff8c333ccccf3
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 18944647327
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc03103080cc00003000f30c33
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 18944647347
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc33103083cc00000cc00c4c33
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 18944647367
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcff300fccf33ccc0f30fcc0c20cc43020f300000f000cc00c4c33
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 18944647387
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33cc3333cccff303080310cc40cc00000c00f30c33
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 18944679427
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0f00fc0ff00cc00003c00fc03cc0
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333030b03330ccf0d3037c0d0c37f0d
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fc3f303cf0f333cf3f3
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 18944695427
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f0034c0d0308c3c03f3c000000c0000f0031
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 18944703427
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d0308c3303f00310003c0030f000d
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 18944719427
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340c230cc0fc0003c0030f0031
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 18944751427
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d00c703130f4c3c03f0cc00003c00f3030fc
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcc2c0ccc33030b0c23cf7f3df008cc2
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 18944775427
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c230cc0fc0003c0030f0031
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 18944783427
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f43f130f40fdf3f00fc33f0c3c0003c00f0f0031
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3300fc3c2fff40c230cfc3f
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 18944799427
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc00c7c3c0003c0030f00fc
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fc03f0308c33f0ccc3f
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 18944751447
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf703130f433d03f30fc0000cc0f300031
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cc03fc308cc2fcf7c02030bcc2
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 18944783447
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f40310fc4cfc00000fcf3f0c3d
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc3303083c2f0cfc3f
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 18954247467
noncomputable def c766tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03c000000c0c3033c0
noncomputable def c766tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc7ffc0ff33fc3ff0031
noncomputable def c766tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c766tlll c766tllr
noncomputable def c766tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308302fcc4002c00b302
noncomputable def c766tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00e0f0b3c20038c0e
noncomputable def c766tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c766tlrl c766tlrr
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c766tll c766tlr
noncomputable def c766trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38ccefc380cec33bcce
noncomputable def c766trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cc33300ccc33f0ccf33
noncomputable def c766trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c766trll c766trlr
noncomputable def c766trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fc03f0fccff3ffcf03f
noncomputable def c766trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c766trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c766trrl c766trrr
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766tlll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlll.values = true := by
  decide +kernel
theorem c766tllr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tllr.values = true := by
  decide +kernel
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c766tlll c766tllr (by decide +kernel) c766tlll_closed c766tllr_closed
theorem c766tlrl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlrl.values = true := by
  decide +kernel
theorem c766tlrr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlrr.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c766tlrl c766tlrr (by decide +kernel) c766tlrl_closed c766tlrr_closed
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trll.values = true := by
  decide +kernel
theorem c766trlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trlr.values = true := by
  decide +kernel
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c766trll c766trlr (by decide +kernel) c766trll_closed c766trlr_closed
theorem c766trrl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trrl.values = true := by
  decide +kernel
theorem c766trrr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trrr.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c766trrl c766trrr (by decide +kernel) c766trrl_closed c766trrr_closed
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 18970247467
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038002030800e0ff003100000c003f0331
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ccccf300fcc333c38cce00cc333
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 18944647527
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0310cc40fc00003c00ff00c2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 18944663547
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c2ccf3400c230334c3f1c003433cd00fc40031c00c700fc0000000fc3c3f303f1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff00fff03ff0c3ff003f3c0ff30fffc0cf3fc20c0cccfc203f0b0fc20ff08003f
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 18944679547
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc40031c00c403f10c3f330fc0000000fcc03f0f0fc
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc20030b00c23030833cd00f3703cd30f3733cd
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffc0cc003fc00fc303333f083fc2cff08f033
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ffcc3fc03ffc0ffcc0ff3c0fc00ffc03fc30ff
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 18944695547
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00003000cf00fc
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3083cd3f37fcd0334ccd00c40f10fc7ccd
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 18944703547
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc00c4331f3f03fc00000fc33f0ffc
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20f34fcdff34f0d3037c0d0c37f0d
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 18944719547
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00000c003f3cfc
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cffcd0fc43cd3f340c2
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18944735547
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40c20fc43fd3ff4ffcfff0cfc00000fcf3f0031
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18944759547
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffdf3f003100000fc33f03f1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18944775547
noncomputable def c776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cfffd0fc43fd3ff40c2
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tll.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18944783547
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffdf3f003100000fc33f03f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 18944799547
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cfffd0fc43fd3ff40c2
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f3fccccf3f3ccff3
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 18954247567
noncomputable def c779tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03c000000c0c3033c0
noncomputable def c779tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc7ffc0ff33fc3ff0031
noncomputable def c779tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c779tlll c779tllr
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33830ecc3800e3f0bfc2c0383c2330bcc2030bf310008302c30b3c2
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c779tll c779tlr
noncomputable def c779trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffce00cf3ce333bcce0f38fce
noncomputable def c779trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfcf30fcc0f30cccf33fccccf3
noncomputable def c779trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c779trll c779trlr
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3fccfcf3ff0fc03fc0fcc3f0cfc0ff
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tlll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlll.values = true := by
  decide +kernel
theorem c779tllr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tllr.values = true := by
  decide +kernel
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c779tlll c779tllr (by decide +kernel) c779tlll_closed c779tllr_closed
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trll.values = true := by
  decide +kernel
theorem c779trlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trlr.values = true := by
  decide +kernel
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c779trll c779trlr (by decide +kernel) c779trll_closed c779trlr_closed
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 18963847567
noncomputable def c780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c00003000cf00fc
noncomputable def c780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f380ce00c40c20f08cce
noncomputable def c780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c780tll c780tlr
noncomputable def c780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300fccf3f0ccf33fccfcf3
noncomputable def c780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c780trl c780trr
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780tll_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tll.values = true := by
  decide +kernel
theorem c780tlr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tlr.values = true := by
  decide +kernel
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c780tll c780tlr (by decide +kernel) c780tll_closed c780tlr_closed
theorem c780trl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trl.values = true := by
  decide +kernel
theorem c780trr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780trr.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c780trl c780trr (by decide +kernel) c780trl_closed c780trr_closed
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 18970247567
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40023ff3ffc00c4cfcf3f03c000000c003f03fc
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38f0efc383ce303bc0e03083c2003830e
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 18973447567
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00000c003f3cfc
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0ccfce03083c20f3bfce
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 18995847567
noncomputable def c783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00003c003f3cfc
noncomputable def c783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cc3fe0cc40c20f08ffe
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c783tll c783tlr
noncomputable def c783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tll.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tlr.values = true := by
  decide +kernel
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trl.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783trr.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 19005447567
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c003f3cfc
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccffe03083c20ffbffe
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff333cfcf30fcfff3
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 18944647587
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0fccf3333ccff303080310cc40fc00003c00ff0c33
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 19008655267
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x80c203370cd333703103c700c000000c00c70f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00ff03f30fc03330cf3c233083c23f0bc33
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 19008655287
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c203370cd333703103c700c000000c00c70f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0fcc3f00ccc330f0b3c23f0bc33
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 19008655387
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f30cc3c200cfc3333340f1033700c000000c00c40c2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 19008655527
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf330f340c230cccf3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 19008655587
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc000003cc0f30fc
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bfcd03083cd0334ccdf334fcd
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c790tll c790tlr
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3fcfff3f3cfc3303cccf30fccc3f
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 19043871207
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c233340cdc33400200340f1c3c40310000c00c0c700d
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30ff03e00ccfc20f0b3c200f8c33
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 19059871207
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03343cd030803100000c00f00331
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303f83fe30cccf3
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 19008695207
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc3cd030803100003000334c33
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 19008703207
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc3cd030833100000310334c33
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 19043911207
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0d03c7fc000c43f1f303f003303c000000c003c00fc0
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0803e0c0bfcd00080c20f34ccdf337f0d0c34f0d0334fcd
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f303ccf33fccccf3f0cc03330ccf3ef0f833efcf8333
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3fffcc03ff0fff3f
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 19008719207
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc3303083c2f0ccfcdf3343cd033400000c40f13337fcd
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0ffff3f3ccff300fcf3f
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 19008735267
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2f3f70fd33f7002c3c703103c7c0c0000c0c00c40fd
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff0cc03f30fffc200cf3c2f3083c23f08c33
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 19008735527
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303f43fd0308f33
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 19008775207
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0fd0ff403100003c00cc40c2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 19008783207
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083fd3ff7ffd03f4cfd00000310fc7cfd
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 19027991207
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f38303300f083ffd0030803ce033f400fd0c3f40031000000f00030c43cfd
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc3c3f0c0fc0c3f0fcfcf3f33ffcc3f330f0ccfc333fccc003f
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 19008799207
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0c20f08c3303f4cfd00000310fc7cfd
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff00fcc3ff0fccff
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 19075847527
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 19079175207
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f403100000c00f00331
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff300fcf3303383ce30cccf3
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 19091847207
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc0ce0f3803100003000308c33
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 19095047207
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3ccccf33fcc0ce0f3833100000310308c33
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 19107847527
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33ccff300fcc3303080fe0ff8f33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 19123847207
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccf330ccf333fcc0c203f803100003c00cc43fe
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 24384751427
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c403dc0f703c0000c0000f0031
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c3c308cc2c00f0c3
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 24384775427
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0cf433100f40c20cf0cc000f0f000000c000300031
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 24384783427
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f100c40f13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff030c0c20f083c33ff7cfd0ff40fd30f7c3d33f7ffd
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 24403847447
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0338ff103083ce3cc403130c403c00003000cf0cf1
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 24407047447
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0338ff103083ce3cc4c310cc433c000003c00c4cf1
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 24410247447
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce030cc31000003c00c4302
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 24413447447
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc403c00000c00f0033c
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc3ce3fc40c20338303
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 24435847447
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0fe3fc40c20ff8f3130c43310cf00000f0003c00c4cf1
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 24384647467
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030ccc2c00f0c3030b031300b03c000003c00c70c2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 24403847487
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4ccc0000f00c3c00c00c30000000c00033000c0c0
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c030cc0c00c3003380cce0f0c43331003083003
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 24407047487
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310cf003cc0f33000003000c30333c
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fc30ccc3c0fcc033c0c0cec308cc2c3380c3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 24435847487
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30800310c0c40f31000f00f3c00000c00000f00c0fc
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff000ff303f03cfc0cc3003f830030030c33c3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 24439047487
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c310fc40c203f03fc000300000f0031
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f300c0c30f0cc3f
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 24467943207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f033833d03083ce3fc4f3133c4031000030030c403d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 24499943207
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0fe0cf40c20ff8ff13cc4cf130c40000f000310cc403d
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 24547975207
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00f833d030833e0cc4cc000c4f000000c00030003d
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 25043847227
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c313cc40ce3c330c030303000003000cc00031
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 25047047227
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f03083313cc40ce00c4c0c3c333000003000c300c31
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 25050247227
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f300c4c3100030003030302
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 25075847227
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc0c230c43313cc40fe
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 25079047227
noncomputable def c829tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x278a217772ca3a975ddcb28ea000872c9e280021cb28ea217772cc51c0001081d3c00004200000000040013c0000408751c000108313c0000420
noncomputable def c829tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d47010ba5cc51c042e970009dd77c44a3a775df112789dd77c44002685df1128e9a177c440026000b1128e98008c449e260023112789a177c44
noncomputable def c829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717201692460) c829tlll c829tllr
noncomputable def c829tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d77281a3a800216e713c2eeba5c00000008a040002177281c51cbbae97013c2eeba5c74f0042e97313c010ba5c751cbbae971d3c2eeba5c
noncomputable def c829tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2789a1775e1002775dd78678980085e1002685dd7868e9a1775e19e2975dd6e400980085e1a3a885dd6e678a21775b9a3a975dd6e68e980085e1
noncomputable def c829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717103719865) c829tlrl c829tlrr
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84826700380) c829tll c829tlr
noncomputable def c829trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eebbce751cbbaef3813c010bbce74f0042ef3b13c010bbce0000042ef39d47010bbce9e2775dd78400000453020000bb94c0b147010bbce
noncomputable def c829trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31472eeb65204f0bbad949d3c010b652c4f0042d949d472eeb652751c042d94b147010b65204f0bbaef39d3c2eebbcec4f0bbaef3813c010b652
noncomputable def c829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386362477518) c829trll c829trlr
noncomputable def c829trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x278621778afa39975de2be8e600088af9e1800222be8e621778af000d75de25c000005199bc4f0bbad9480030002897000c85de25c0002ef199b
noncomputable def c829trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4f0bbc66cf1472ef19b304f0bbc66cdd3c2ef19b374f004466cf13c01119b3751c04466cf14701119b304f004466cdd472ef19b3
noncomputable def c829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716127951023) c829trrl c829trrr
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2009020151378) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811556754913) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175dd0bbaeeb021600200010000), (unpackWindows 11 3 5 0x189e1d3c02789e294752789d1d300278a39d470000), c829t⟩
theorem c829tlll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlll.values = true := by
  decide +kernel
theorem c829tllr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tllr.values = true := by
  decide +kernel
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717201692460) c829tlll c829tllr (by decide +kernel) c829tlll_closed c829tllr_closed
theorem c829tlrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrl.values = true := by
  decide +kernel
theorem c829tlrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlrr.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717103719865) c829tlrl c829tlrr (by decide +kernel) c829tlrl_closed c829tlrr_closed
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84826700380) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trll.values = true := by
  decide +kernel
theorem c829trlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trlr.values = true := by
  decide +kernel
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386362477518) c829trll c829trlr (by decide +kernel) c829trll_closed c829trlr_closed
theorem c829trrl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrl.values = true := by
  decide +kernel
theorem c829trrr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trrr.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716127951023) c829trrl c829trrr (by decide +kernel) c829trrl_closed c829trrr_closed
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2009020151378) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811556754913) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 25024655267
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30800dc037002f0300310000c003033031
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 25024703267
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7f00c000c7300c0000030000c030f00c
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c0308c002f00c4000dc0037c002
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cff0c20c30b30c23c30b0033
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0f30c3cf30f33c3cc003f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 25024711267
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c0c0000c00f03000d
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 25024719267
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4fb2252a9a3d67a94a550cfb2000a9a13ec804aa68f59e0009543d67804a55000000000403cc480001000032000bd33d67894a550
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x322a535153eb004ad3d4fac252b4f53eb294ad3d00134a6bdd00000002281066201529a00988954a680262a5529a33e60002d25
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369198340712) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000a65c09f2a94b6acf98000120c000535d48300000114c0819f000060a067c015359409f0954d65027ca55359409f0a94b6a
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12aa6a3ec09f295acdb00014a6bb9c00c8a9a8fb4fac2551f4d3eb29547d300014a6ba9c19f005acb34fac0151f4c09f095acdb
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 343195) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1252609349) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a6954a0a9452a8255002a294a129401280010000), (unpackWindows 7 3 5 0xcf809f00194fad9f300048000), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369198340712) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 343195) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1252609349) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 25024791267
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7002f0300310000c003033031
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 25024799267
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7002f0300310000c003033031
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc200cf0f3
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 25024655287
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c400dc037c0c0000c003030031
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 25024695287
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fcc00d00308c0330c0300031000003000cc000000d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 25024711287
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c0c0000c00f03000d
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 25024775287
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc3000310c033300c0cc300cc00f30030c0000033000cc3033cc0
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033f303cc0cf3333cc0cc2300ccc33d300f4033d0030800f3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 25024791287
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c403dc0f7c0c0000c003030031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 25024695427
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc00d30340c200f0c3c0000c00f000031
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 25024703427
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340c203cc0310003c0030f000d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 25024775427
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c203cc0fc0003c0030f0031
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 25024783427
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03cc3f300ffffd03083fd33f7cfd3ff43c2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 25043847447
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c31fcc433c000030030f0f3c
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f380f300fccce3fc7ff103083ce
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 25053447447
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3f380c233380f3f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 25024655467
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30800dc037c02f0f00310000c0030f3031
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 25024695467
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0c0f0003100034f000000003000cc000003c
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033003cc00c20c03430023c008c033
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 25024711467
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c034002c008031c0c4c3c0000c00f0f000d
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 25024791467
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7c02f0f00310000c0030f3031
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 25024799467
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30803dc0f7c02f0f00310000c0030f3031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fc0f3330bcc2c0cf0f3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 25024695487
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc33f0340c2f0cfc3c00c403c0003c0030f0c0d
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 25024703487
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300ffc0d030bc3300c400d0003c0030f0c0d
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 25024775487
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0308ffc00c4c3d03f0cfc0003c0030f3cfc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03cc3f300fc0ff
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c855M : Machine 4 := unpackMachine4 25024783487
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f7c3d03f7cfd0fc4ffc00c4c3c0003c0033f0c3d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f300ffc3303083c203cfc3f
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 25050247567
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce03cc3020000c3c00c40c2
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 25107855207
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c0d3c340ce30c70c000c43000003000cc00f31
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 25111055207
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c0d3c340ce0cc403130c73000003000c300f31
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 25114255207
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f330c4c0d000300000c4302
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 25117455207
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fc3ce03080ce0ccccf13fc4031000300030c4c0d
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 25139855207
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc0c23cc4c0d3c340fe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 25107871207
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x470228162ae00018558648000281d2920000a040000002281057402e24a15764a38928000000004000004a3810055d802e246015d4a38928
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5c4a3a74ab971264562af1c499174abc712645002a000b4f400ac702d3dd2ae5c4a2c58abc7128b1d2af1c4a2c58ab9712645
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695328315569) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1894715aba50005c2655d802e15295764a3854a0574000142815d4a3850a55d80000c08000004530200018114c0aec30005c26
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae958946f8c000604fa9bbb140016f8eec56251be3000c0009e5c0034702797ae95894717aec30000483ae94000120c000004fa9b
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214080810078) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2893097193) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a3801711c48b896251000b1c080010000), (unpackWindows 9 3 5 0x2bad2aec55c00aaaecae95762aec30000), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695328315569) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214080810078) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2893097193) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 25139871207
noncomputable def c863tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f427d86805fc02f68a357f00bda2805fd09f61a017f00bda1800000000400000427d100000149f440357f00bda18
noncomputable def c863tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb8002f3df2920000a04000000228100013e88a06febf68d878d5fd49f61a2feb800d878bfafd8361e3c648000281
noncomputable def c863tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102897277032) c863tlll c863tllr
noncomputable def c863tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3dabcfb0f65d5fd46c3577dab8000f65bfae0017d9757f41b0d5d05fc06c357757f01b0d5d05fd06c357417f51b0d5d
noncomputable def c863tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7445302f6ae5ed27e757f000030200000114c0bdabcfb09f9bfafda4fd97dab97b4f65002f3ec27e400b97b49f9
noncomputable def c863tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3293155770213) c863tlrl c863tlrr
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3170512701) c863tll c863tlr
noncomputable def c863trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f427d542bfb4003550afed760d542bfb5da3550afe30005ea605fd09f542817f527d50af5fc0001a5afe50005ea6
noncomputable def c863trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2fe500004830001da4fb7afed7693edebf8c000120c0007613edef5fd3ec1b3bd7f17b46ced5fc02f554afed7613ede
noncomputable def c863trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3676310066498) c863trll c863trlr
noncomputable def c863trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f4279babd5fc02e6eaefed7619bab05fd09e6eaefed0019bab000d3e89e5c000004fb9b0001d13ee6c17f00b9bab
noncomputable def c863trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbf95da4f3defe50005cf7bf95d84f3dfda54fb0cb7d5fd49e6eaefed7699babf69400032dfda517b4cb7
noncomputable def c863trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102897261483) c863trrl c863trrr
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316503) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102810780938) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x293ec27d017a5ed3b49f6139f61da37b06800d000b3e880010000), (unpackWindows 9 3 5 0x6afe05fd7f6afebfb57002f7f2afe30000), c863t⟩
theorem c863tlll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlll.values = true := by
  decide +kernel
theorem c863tllr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tllr.values = true := by
  decide +kernel
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102897277032) c863tlll c863tllr (by decide +kernel) c863tlll_closed c863tllr_closed
theorem c863tlrl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlrl.values = true := by
  decide +kernel
theorem c863tlrr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlrr.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3293155770213) c863tlrl c863tlrr (by decide +kernel) c863tlrl_closed c863tlrr_closed
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3170512701) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trll.values = true := by
  decide +kernel
theorem c863trlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trlr.values = true := by
  decide +kernel
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3676310066498) c863trll c863trlr (by decide +kernel) c863trll_closed c863trlr_closed
theorem c863trrl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trrl.values = true := by
  decide +kernel
theorem c863trrr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trrr.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102897261483) c863trrl c863trrr (by decide +kernel) c863trrl_closed c863trrr_closed
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316503) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102810780938) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 25107879207
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33331cc0c40c31cf0c43f0000000330003c000031
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc733f10ffc73cf10c3c730f10f3c433f1
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfce00f38c3ce03f38c0ce030343c0d00308ccce
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc00f3000fc0f33330cc033330ccccf33
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 25139879207
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300dc00c730310c034f3c00000033c0ccf000031
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2cfc3430cdcc337cf0d03c370f0d33c343f0d
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f00cc00f3c03cfc0fe3030bc0c2303f8c033
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff03f30c3cf30f300fccc3f3
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 25107951207
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00f3f03cfc0ce3cc0800c2f00cf3c3dcc0f43c3dcc0c400003cc0000310c0f4f002
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 25088775367
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc3d00000cc00c4302
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 25088775427
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c203cc0fc0003c0030f0031
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 25155847327
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e03380f300c4c31000300000300c2
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 25155847527
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf0e3cc40c230380ce
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 25187903207
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308c3e03cc00d0003c0000c4c0d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 25187919207
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c40c2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 25203847367
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03cc30200000cc00c40c2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
