import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c0M : Machine 4 := unpackMachine4 1667045267
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf0fc8f3203c80c330c803100c800c00003000c30332
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1737445267
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c800e030c33100c80cc000000c00c4c32
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1769445267
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc403230c4331ccc70cc00c700c000000c0333031
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3c0c3c30fcf2f0c8cf200f80cf
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1772645267
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c803e030c33100c80cc000000c00c4c32
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 2342245267
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c30f30033c00fe0c0c833f2003cc0032000c40f310c030000000f00000c00f30c032
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 2374245267
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4031000000cc033031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033fcce00c8c3233380f3
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 2380645267
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033fcce30cb00e33380f3
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 2383845267
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000000c00c43f1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c0f330c8ccef33b0f3
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 2412645267
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3f13fc7ff100c7031000000cc0303f1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3f80f3f0cbc3e33fb0f3
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 2415845267
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f0c43f1cfc4031c0c400c0003000c030c31
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cff3f80f330cbc3233fb0f3
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1987109287
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c0c400dc034c0cf03000c0000c00c030031
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3f0c8033c0cccf3
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1987189287
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c0f703100f4c32f3330cc333000c0000c000330031
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f3f3c8033cfcf00f
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 2374245367
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3233380f300c43f1000000cc030032
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 2380645367
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323cfc7f3f1000c803f100000000c000c433f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003ccc0f3f03ccf0ce3003bc00e0c33bf0ce
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 2412645367
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cfc3e33f80cf30c83f100cb00c000000c00c7c32
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2415845367
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c31f0c700c00030000030031
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333c0f330cbc3233fbc0f
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 2377445387
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cff038c32303803333c40f1c3c4031000000cc0c7cf1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1667109427
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c300c800d0c34c320cf0cc000f03000000c003c00031
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 2179109427
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03403230c7c31003703c00c4c00000300000f3031
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33ccf3f3cc0f330cbc32c3ccc0f
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1539189427
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20f0c0310000c0000f003d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1667189427
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0f20f0cc3200f433d3cc833c3f0003c3c0000030003003300031
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1731109487
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f033cccf00fcc30003c0003000cc0303c
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c37331c0c4c310cc4f31
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcf2300cf033ccbf32c0c8c32f0c8cf2
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf330cc0f3c3f0cf
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1731189487
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3033c00003000cc0003c
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4f3100f703d30c4331cff0031c0c7331
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0fcf23fcbff203cb0f2f0c8f32fcc8cf2
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cf303cf0f0f0f3c33f0c0cf
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 2454245487
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf3ccc3ce30cccf33cc803130c803c00003000cf00ce
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 2457445487
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3130c8331c0c4c31ccc40fcc3f003c0003000c0f0031
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3cc33303c0ce33cbcf2c3380cf
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1676645547
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0ec3cb3f23c3b332c0c8c3200c400000f033c03c4f32
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2316645547
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc70f31000c4c3fcf0ff3003100ff3c3c0000f303c00000003c030f0303fc
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc4fff1f3fc70ff133fc43ff1c03c7ff31003c73f31f3cc43f313fcc40ff1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf38f3cef0338300e3033833cefcfcb33f23cfc83032000c8c0320cfcb000e
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3ccfcff3f3f3fcf03f3c00cfc033c30f3003cf00f3cc3cf0fcf
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1318317547
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3230f800f00c40f10003c0000f0c0d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1318397547
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3230f80310003c0000f00f1
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1411061567
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20f0c00d000003c00c40cd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1411077567
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c83c3003c0cd000003c00c4c32
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1411141567
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff40fd30f7c3d33f40310ff33fc03f000000f303cc3f3c31
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3c3033fccf3fcbcf20fc80f230cbc3233cbff2
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1411157567
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f43fdcff003130c40fcc3f003c0003000c0f03fc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cc0f033cccf0fc8ff2f0c80f233c83c3
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 1510245567
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c80fe0f0c031000003c30f0c32
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2051061567
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fff3033f3f3c3c83f33fccc323337ccdc0c400000f0031c0340f2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2051077567
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033cff30fcf3f3ffcc0f2f334c32c0c400000f003133370f2
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 2051141567
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7c31f0f7cfdcff30fc0ff303c000003c03f0031
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cfffc83f23fc8cf2f0c80f2f3c83f3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 2051157567
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff4c32f0c403130c4cfd0ff00fcc3f003c0003000c0f33fc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf0fccff2ffcbcf203c8cf20fcbc0f
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 2150245567
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c8cfe0fcc031000003cf0f0c32
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 2374245567
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff33fc00c40fc000003cc0f30fc
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f383f3033cff203c8cf20fc8cce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 2380645567
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f1f0fc433f1ccfc403f1c0fc4003100000003cc00c4c3f1
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032003cbfff1000cb00320ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ceccf3b30ce3c33bf0ce3033bc0cec0038c00ef003830ce
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc033f03f330fcfc3f3303cfc0f3fcf3800f3c03cc03f3
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 2406245567
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3033ccfe30c80f23ffbffc00c7c3c000003cf3f03f1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 2412645567
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2f0c83f130c80f2cff30fc0ff303c000003c03f0031
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cffffbcfe3ffbc3e3fcbff233f83f3
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 2415845567
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf230cbc32f0c403130c43f10ff00fcc3f003c0003000c0f33fc
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf0fcccfe3ff8ff2f3c83f2ffcbc0f
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 2380645587
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000003c00c43f1
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033fcce30cb00e33380f3
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 2383845587
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033c0f3333bccec3cfff1cfc4ff1c0c400000f00310fc4c32
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2947069207
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf0fc8f3203c80c330c830d00c803100003000034332
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 3014269207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c800e030c0cd00c833100000310034c32
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 3046269207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03e30c8cf2030c00d03340310000c000cc4032
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 3593469207
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f3433100003c000c400d
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033c0ce33c8ff200383ce
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3599869207
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd0f3403200c433100000c00f0000d
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc00f033c3ce3fc800e0338033
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3631869207
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc70031300c4c3c00000003c0c0f000031
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcb03cd30f37000d33cc43f310003403cd
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c51tll c51tlr
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3f0fcf33f3cc0cf0033f00cf03f3f00f3c03f800f33cfcb30320cfcb33f2003f8300f
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 2806277207
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf000ccf200f80c300c800d033403100000c00cc4c32
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 3587077207
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8033003c00d033403100000c00cc4c32
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 3267109287
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf3f0cb03303cfcf3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 3654317207
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0c3400dc03730d3cc403130c73000003000c3000f1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3330cc333033cc0e3c3bf32f0c8f32f3c8033
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3686317207
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3230f803303c400d0003c0000c4c0d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 2806357207
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3033cc32c0f8c0300f433d0000cc000c7032
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 2947157267
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc833d00c8c320c300310000300003003d
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330c3c33f0cf0303c83f2300c0c3
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 2947157367
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030ccc3300cc323cc8f030cf403100f400c00003000c30032
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 2947157527
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c7003c000c4c0c00000000c0c0300003c
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4003dc00f4333100cc7033130cc73331
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf0f20c00c30f2303f43032cc0cb30f2
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cc3cf0cf3c03cf0033f00cf3033f03cf
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 2947157567
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3c33f0cf0303c8c03330cc3200f433d0cf00000c0003c00c4f32
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 2947157587
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330c0cf3c0cf32300c0c30cf403100f403c00003000cf0c32
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 3126357207
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc70031300c4c0c00000000c0c03000031
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400fdc03f4003d30cc43331cccc7003d
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f003e0c00cf0f2cc0c830f2cc3c8003e
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cc3cf0cf3c03cf0033f00cf3033f03cf
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 3587157327
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf3cccf3230cccf30cf403100f40cc00003000f30c32
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 3587157347
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73313cc403d00c703100000ccc330331
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf30ccc0f30c8cf2f3c80cf
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3587157367
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100017388a0593a1d6b74c0320b5add3193a2d6b74c0018001dd3193a00eb74c000000004000003ae71000000ebe44000c81d6b74c
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaeb9d2280c82d6e9dd64e8b5ba774002800048a64e803ba7740c81d6e9dd001800026940063ae79a50018ebe669593a1d6e9dd
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99754625) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc99dd7a1f0326b75e87c0000009617000173a585c0005f296170326b5baf480c98000383000003baec80062d6ebc2032675baf480001dd7383
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x326b75e99e749ad6b5bb0018b75e13c0c99dd7a67642675ad6ee7499d6b5bb9d26001d6ed90980eb5bb9d2603ad6ed909ad6b5bb
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48069811) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927114) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x75f2b75ceebad6e3adc03b96b59d6b01d6eb9c0038000), (unpackWindows 5 3 5 0x3274032606400060000), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99754625) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48069811) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927114) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 3587157527
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3f03fccff0fc000003c0cf000fc
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433dccf403d0cc73313cc703d
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccff2ffc8cf20ff73fd30cbcf2
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3fccc0f033cccf
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 3587157567
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c43fccff00313f000fc00003c0cf030fc
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f703dccc4f3100f433d
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33fcbff230cc3f230c8cf2f3cb3f2
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 3587157587
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3f03fccff0fc000003c0cf000fc
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f403d0cc73313cc703d
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffc8c3333cfcf2cff4c3233c8ff2
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3fccc0f033cccf
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 3734357207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf3ccc3ce30cccf33cc833d30c8031000030000f40ce
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 3766357207
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4fc000003c0cf00031
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83fdcff40fdc0f433dccf70fd
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fef3c8ff2ffcb0fe
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3fccc0f033cccf
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 3279981207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f033033cc0ec0f4c32f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 3311981207
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c70310003c0000c40f1
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703d3fc7ff100f4c3d
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30c8c3ef0f8ffdf3f43fdcff7ffd
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f0cff33fc0f3ffbffef0cc0cf
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 2627189247
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00000cc00c4c32
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 2627189287
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c83c3003c03d00000cc00c4c32
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 2627189487
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf303c0cfcf0f0f20f0cfc330cb03100f70fc00000fc00c40f2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2819189207
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c83c300f400000c4c32
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 3267189247
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f40310000ccc3f3003d
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3f230c80f233c8ff2
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 3267189287
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033cff30fcf3f3ffcc0f200f4c3200c40003333cccc0c70f2
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3267189487
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc0f033cff30fcf3f3ffcc0f200f4c3200c400033f3cfcc0c70f2
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 3459189207
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3f43fdcff703d000003100f40fd
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3f333c83f23fc80cf
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 4940645207
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ff1ffc43f10000031c0c73f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033fcce003b00e33380f3
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 4559981207
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033fc0e30c800e3038033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 4262269207
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8031003430d3c00cc00000c000c00fc0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf80c30f0c3f20cc8f3203c803e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 4262309207
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0cf80c33cc803230c803e0034cc000c43000000c003c0030d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 4966357207
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0c403d0000c0000c703d
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc33cc3330c803ec0f8cf3
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 4134389207
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e0f0c03d0000c0000c4c32
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 4262389207
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e0f0c0f230c8f3200f803d3f000313c000003000300330033d
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 4262397207
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f8c323cc833e00f4cc000c43000000c003c0033d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 4271845267
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f320c3003100003000030032
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330c3c33f0cf0300f833e300c0c3
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 4271845367
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030ccc3300c03e0cf8f0330c803100c800c00003000c30f32
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 4271845527
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c83cf2303c8c0320c0c830f2000c4033c03cf00cc00000000c0000f00331
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c330f0ff0c300f0fc3c30030c30c00fe33fc8003e033f833c3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4271845567
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c3c33f0cf030cf8c03330c0f230c8f320cf00000c0003c00c403e
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 4271845587
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330c0cf3c0c33e300c0c33cc803130c803c00003000cf003e
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 4335973207
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4331ccc4f31330003100000c0c303031
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f233cbcf230cb3320cf733dc0c8f32
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fe0cfb33effc803ec0f80fe
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3c3c0cf330cfc3303f0cf
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 4591909207
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc0d0003c0000c4c32
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 4591997207
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30ccc3d0003c0000c4c32
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 4911845287
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30031c0330c0cc000c4c3c00000003c0c0f0000cc
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f20c0c833f2ccfcb3f31c3cc4cf310fcc40032
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc0cc00f3c03ccc3fe300f803fec0ff83033
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfc3f3ccfcf0ff3f30cf0033f00cf0c33c0fcf
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 4911845327
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf3ccc33e30cccf33cc803130c80cc00003000f3003e
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 4911845347
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf2c0cb3313cc4c32c0c73cc00c70cc00000cc0f30331
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf30cc3fecff80fe00fb03ec3f8cf3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 4911845367
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100017388a058fa1d6b83c0324b5ae0f18fa2d6b83c0018001e0f18fa00eb83c0000000040000042e710000010be44000c91d6b83c
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x31eb5c2f4800000f0bb20018b5c2f280c79d70bd200180001e9800642e77a6000a0001228002c2e748a000b0be522800642f97a6
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99754625) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc79e17a1f031eb85e87c0000009617000173a585c0005f2961763e8b5c1f780c78000383032475c1f798fa1d707de0324b5c1f780001e17383
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x31eb85e99d927ad6b5c37d1eb5ad70c0c79e17a677d1e03ad70d9279d6b5c30018b85e4fdf4780075c3649e03ad70df479d6b5c3
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48331955) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716377290718) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x85f2b85cf0bad703ae003c16b59d6b01d70b9c0038000), (unpackWindows 5 3 5 0x31f40324063c0060000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99754625) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48331955) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716377290718) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 4911845387
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c8c3f20c3c83032303c8ccf200cc40fcc000c400cc000000cc000f30c032
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf0cc3c3ff30c03c3f0f0c3cc033303ccc0cfe000f800fe0c0cc33f3
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 4911845487
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8031c0c43fc00000fcc3f33fc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33ccf300fb03e30ccc0f
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 4911845567
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001228000000228100019388a064f500078d40000000040000047271000018001e2f2cf500078d4
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c72cad2780f1caa7d9e03c72a800647277a693d40002a7acf50000a9e00180001e9a52780f1caa
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745698442) c104tll c104tlr
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d9e001d51e5278007547b49e001d51df691e3993f94a478e64fed291e3993f63ec78e64fc00064e9617000078e4e0c0000009617031e0000e0ed2900f17e67da403c5f998fb00f17e67aaa0000e0c0c79e39b1f
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553627482086) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e3901e31c9c0038000), (unpackWindows 12 3 5 0x63ecfb4ad294a527d9f693e527818f001967aa4f50000), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745698442) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553627482086) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 4911845587
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc40ffc33ff00031303f003fc000000fc0003f0c3fc
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffe303f803fe30ff8003e0c0c833f20ffc8c03e
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30cfcf33f303fcf30f30c0cf30330c3cc03f3
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfccf3c0fcf0ff3f30cfcc03c00cf0c33c33cf
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 4975893207
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0cf3ccc33e30cccf33cc83cd30c80310000300033403e
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 4975973207
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8c32ccc8f320ff73fdccf40fdc3f7032
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03ecfc8ff2ffc833e
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cf303cf0f3ccccf33fcc0cf
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 5350373207
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf000ccf200f80c300c833100f40c00000c0000c4c32
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 5827109227
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c800d30c7c31c037c0c00c4c0000030003033031
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33ccf3f3cc0f3f0c8033c3cc00f
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 5827109247
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0300310000c003033031
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 5827109287
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c034032c0c8031c0c4c0c0000c00f03000d
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf3c0cc0f3c3cc00f
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 5827109447
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32003700d00c8031c0c4c3c0000c00f0f3c31
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 5827109467
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0f00310000c0030f3031
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 5827173207
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8033003c33100f40c00000c0000c4c32
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 5830381207
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c403d03c70f133c703130c4c00000300000c7c31
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff03803330cbc32303800f
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 5833581207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033fc0ec0f4c323038033
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 5839981207
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c03330c8c0ef03b033
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 5865581207
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70f133c7cf1c0c7c310000c0000c40f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00ff0c8c3ef0fb00f
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 5868781207
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cf1f3c403dc0c40f10000c0000c70f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00ff0c8c3ef0fb00f
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 5871981207
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd30c8cfe
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 5827189227
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c8c3200f703d03cbccc00c700c0000c003333031
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 5827189247
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcccf200cc00f30c803dc0f4ccc0000c0000c40f2
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 5827189287
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2c0f4c32c3c8031c0c4ccc0000c00f33003d
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00fc03cff30fcf3f3ffcc0cf
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 5827189487
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2c0f4c32c3c8031c0c4cfc0000c00f3f003d
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fff3003f3f3c0cc3f33fcfc0f
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 6220693207
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5ee03e6fa40071f31fd1bdee03e6fa4000659c281000000004000001f2ce3800000008a040070009fd1
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5f40002478002800058abdf4000247b5a9000038277f403e6fa400700f967dbea40000e09dfd0000382
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4375364738025) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a8000120ddfd0007d66000a7cb17cb57b8007d6603be00034980ef80f9d46bdee001f59bfab8007d66
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be001f3af57d0007ccbfeb4001f32c0ea00f98b30001962dc5c0070000a2f001c7cb28bef7d0007ccb
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46871) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4375766370590) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cb00038000), (unpackWindows 10 3 5 0xefbbfafeb5abeaf7d7f57d5ef7bdc0070000), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4375364738025) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46871) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4375766370590) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 6220773207
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0333fc8c0e33ccc320ff70320cc40000f0003103c4cf2
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 6246317207
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e00cc00f03c4c0d0003c0000c4c32
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 6246397207
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e00cc00f03c4c3d0003c0000c4c32
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 10310245247
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c30c30c03c330f0c30030030c00000c00000303030c
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032c03c403f1c0fc70331c00c4303100cc400f1
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3830f20c038030e03ccb0f3200ccb033230cc8cf32
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cfc033c30cf00f3c3cc30330f0cc33330c00cf
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xccc00), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 10313445247
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200cc80cf1333c43032300c400f100000030c000c4c0f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf0cc3b330ecccc8300ecc0380cc3
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 10316645247
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0320c0cb0031003c700f1c0c30c30c00000c00c00c300031
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cccc30f30c00cf0c30c0cc3c0cc8c3320c03b0cc3
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 10319845247
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc83032cc0c80cf1003c700f1c33c7003130c30003100c300000c0003000cc0c30c031
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ccf3033c0ccf0033cccc30f30f00cf0330cc0033030c300e30cc833320cc3b0cc3
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 10326245247
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f130c8031000000c0c30331
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f380c3033cf0e33c8ff23038cce
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 10332645247
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c3200c4331000000c0c300f1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce030c0cf0c38f0e3fc800e3038cce
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10335845247
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc83f100c8c3200c4331000000c0c300f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf3338fce3fc8c0e3c380c3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 10345445247
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f0f1fc3c430323c0c7f03100000030c000c400f1
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0330c00cf3c33cf33e0c0fbf03e0ccfbf33e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 10348645247
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf320cc8f3233c8c3203c43f100c4000003030c0cc7c32
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 10351845247
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032fc0c800f1c00c4f031c03c7030cf0c33c00c00003c00000c300031
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cf3c33cfcc3c330fccc30033cf0033c30c303ec0ccbc3320ccf80cc3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 10367845247
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c43f130c8031000000c0c30331
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff80c3033cf3e33c8ff230f8cfe
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 10313445267
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c00f2000380cc3000c4303200000030c003300332
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
