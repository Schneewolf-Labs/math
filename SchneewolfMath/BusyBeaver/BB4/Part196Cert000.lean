import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c0M : Machine 4 := unpackMachine4 1282247237
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff2ffc8ccfc3c43f200c300c03c73f2
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1288671257
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3c40cdc3340f1c3c700c00c303000c4cf1
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff38c0f00383cecfc8ff2ffcb3ce
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1288679257
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3c40cdc3340f1c3c700c00c303000c4cf1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ffce003cc0f0f3b3cecfc8ff2ffc8fce
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1288751257
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c3f7cf103f40f2c3c703103c700c00c303000c4cf1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f3f3bfcef03cc0e0f38ff20fcb3f2ffcb3ce
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1288759257
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd03c8cf1f3c40fd00c40f100c3030c0330f1
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff38c0fffc83ce0fcb3f23fcb3ce
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1355847257
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c4032c3c80f1c3c700c00c303000c4cf1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03303c3cecf380ceffc800ec338fce
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1419847257
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf100cb0f2c3c703103c700c00c303000c4cf1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303ffce300fc0fcf3b0ce0f3800e3fcbff20338fce
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1483847257
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fcb032f3c403203c80f1c3c700c00c303000c4cf1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033f3bfce303f0ce0f3800e3fcbff2033b3ce
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1547847257
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c803203c83f233c40f1c3c700c00c303000c7cf1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc03000f003303f3ce3f3b0ce00380ce0f3bfce
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1675847257
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fc803233c7cf103c803103c400c00c3030c0330f1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033f3bfce303f0ce0f3800e3fcbff2033b3ce
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1803847257
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c4032c3c80f1c3c700c00c303000c4cf1
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033f3bfce303f0ce0f3b00effc800e033b3ce
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1867847257
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2c3c803203c83f233c40f1c3c700c00c303000c7cf1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f300c00f303f3ce3f3b0ce00380ce0f3bfce
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 2059847257
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203cbcf100cb0f2c3c7c3103c700c00c303000c4cf1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccfceff38c0f0f38ccef3380ce003b00ec33b3ce
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 2123847257
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c8032f0cb0f233c40f1c3c700c00c303000c7cf1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc33ff38c33303c3cecf380ceffc800ec338fce
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 2187847257
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c4032c3c80f1c3c700c00c303000c4cf1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc33ff38c33303c3cecf380ceffc800ec338fce
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 2443847257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c4032c3c80f1c3c700c00c303000c4cf1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c33303c3cecf380ceffc800ec338fce
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 2507847257
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cbcf100cb0f2c3c403103c400c00c3030c030cf1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc33303f0cf3f383cecf380ceffc800ec33bfce
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1295047257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f233c7cf103c803103c400c00c3030c0330f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc0f033f0cfcf38fce3fcbff20f3bfce
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1301471257
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee45fb4ca90001da6e474ee40fb4ca90000000ca05cd776fdbd03b900000a0400051512810001da2a320003dfb4db801ddda29110077000040c00000000601cd70000180000e3ed36e1cd7007dbd0
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee6dfb4767000f4545c5cee68fb47673b9a0001c5c0090fb456e00257ed15b8003800371701dc01f68d807700056a201ddda65a8800000653823b9a3edfae4ee6dfb7eb90000a894e0807776fda36
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947062969) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b7e807dbf6e3edefda0fb4a2a3da280018000), (unpackWindows 4 3 5 0x1dc77340038000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947062969) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1301479257
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x451401f73600098fb6dc082263edb700145007dcd801e00001031138000040c000000006010e50000180836000006000038fb6dc0
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c1a000fb0400a0fb9ea982283ee7aa4f068003ec10000000ca0400076dba1d44e001f5190f0400002819c100000a060870003ea9
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83752375396) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c1001f66e8078007db3604e001f6cd9138007db3601e00015a8813800056a29c11db6e936704000377500000194e0913800056a2
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82263ee61de08a0fb656f8226000e1dc0098fb98779c1a000205c00380038179c11dcf674a087000050f3c1a000205c00a0fb656f
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 125032914) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124631629) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7d1f723ed80018000), (unpackWindows 13 3 5 0x41140029044c009a27004e003c20874e0d3c1b38200038000), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83752375396) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 125032914) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124631629) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 1301551257
noncomputable def c20tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d645695f95c3d2115915a57e570f485915920000d460b164564a570f5182c59245695f95c20f000075800000080c59245600000020311591580000003000000000000000c0075915800000030000000095f95c0c0000075a57e57080c
noncomputable def c20tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x115a570f95f7059245695c3e57dc1645648f95c3186c0004560000e57dc1649158000395f700000000e570c61b1645648395c3186c45649100395c8d6000001dc3e57235845649170f95c8d60000000f95c3186c
noncomputable def c20tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924385940312) c20tlll c20tllr
noncomputable def c20tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x6000e57213145649800395c84c4000001f95c0c5010000000e57236c74000000f95c8db1d007588000000140524562000000050145645600395f4a50759159c3e57d29445645670f95f4a5000000000000c501
noncomputable def c20tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x4400e57e55945649100395f956524564400000e5590075917e570f9565245645f95c3e5594564980000038545159261f95c3e15145649870f95c84c5645648395c8db455915923e57236d1401d64400000e559
noncomputable def c20tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6718374748465) c20tlrl c20tlrr
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 529478070933377684) c20tll c20tlr
noncomputable def c20trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x758000015122592456000005448964564a570f94b7d0000000000c51c080000025703147020075883e57e585c5245620f95f9617145649170f95f956401d620395f961714915880e57e585c5645648000394b7d
noncomputable def c20trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x164564800038516259159295c3e14589645648395f95c460000003e57e57119645648f95f95c460001d695c3e5711964915a570f95c4659245695f9614488000758000395c465924560000e57118000000395f95c46
noncomputable def c20trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 129353649770786) c20trll c20trlr
noncomputable def c20trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1d644000001617491591000000585d15926dc3e570c8e45648b000003525915922df95c3d49600001b00395c323915926c00e570c8e5915920e57214588000000f95c851625915923e5721458800006dc3e570c8e
noncomputable def c20trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1d644f95f956874915913e57e55a1d159245c3e5716870075910e57e55a1d245644395f9568700001100395c5a1d15924400e5716870000077e5703585d15924400000d6874564917e570f5a1c000045c3e571687
noncomputable def c20trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1924145403415) c20trrl c20trrr
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 15397835106) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4794229450073) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x3e57e50e57e595c3e50000e570f95f00395f95f95c70f95c00395c7e570f7e5703000003000000), (unpackWindows 11 4 6 0x4564561d64565924560001d6591592491591007591456491000011000007000000), c20t⟩
theorem c20tlll_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tlll.values = true := by
  decide +kernel
theorem c20tllr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tllr.values = true := by
  decide +kernel
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924385940312) c20tlll c20tllr (by decide +kernel) c20tlll_closed c20tllr_closed
theorem c20tlrl_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tlrl.values = true := by
  decide +kernel
theorem c20tlrr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tlrr.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6718374748465) c20tlrl c20tlrr (by decide +kernel) c20tlrl_closed c20tlrr_closed
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529478070933377684) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trll_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trll.values = true := by
  decide +kernel
theorem c20trlr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trlr.values = true := by
  decide +kernel
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 129353649770786) c20trll c20trlr (by decide +kernel) c20trll_closed c20trlr_closed
theorem c20trrl_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trrl.values = true := by
  decide +kernel
theorem c20trrr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trrr.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1924145403415) c20trrl c20trrr (by decide +kernel) c20trrl_closed c20trrr_closed
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 3) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 15397835106) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 3) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4794229450073) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1301559257
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x125cc60f95f704973000e57dc006cc00395f700001cf95c8d4000070e5723505122c395c8d41448b3e57235048b51f95820f122d40000080c00751f958203000007e5603000000000000c01445400000300007500000203144547e560f48
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d44400039544b5110000e5515125cf95f94c544970e57e5310006c395f94c4001b3e57e5310000257236c7400000000c501000025603140475080000050151150395f4a5144543e57d2942d42000001405151295c8d72d
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7474870050672) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x48b5000e5711801d460f95c4648b51f961448922d40001512200751f961448801d400395c460000180c51c09151260f94b7d0000000c51c08b50895f961612d446560f9544750895f961614544800e52df401d400015122
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5122c0003525d448b9583d4975125cf95c323d44970e570c8f0006c395c323c001b3e570c8f1d44657e5521c00070000d4170001e5603505c7511000014174544a57e56178000095f9586e2d4440000505cb51195f95487
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319770532076614) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128718383342929) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x95f9583e500394f95f0e57cf95c0e571f9589583e56030000c0000), (unpackWindows 11 3 6 0x1b5125d445448b5001d445448b5111d445448b0001c0000), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7474870050672) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319770532076614) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128718383342929) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1304647257
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e6e9b1000e39c66c4000466e2810000000ca040003a6e2813b16000e6c40764dd38b801d938ce2e0076000040c000000006018b6000018001d801ce2e0ec40000281
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xee9b985c003c66e6173b16000185c0038003617000e39b985c0004e3371e01d800156880004dc5382000f19c66c400000653820001374dc78076007372e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000806833) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x138ce6e980738ce2e9c4738c66e74dc39b80018000), (unpackWindows 4 3 5 0x1d8762c0038000), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000806833) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1499847257
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c3c730f1300cb0031000c0c0303003000f1
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3203cc83f32cfcc8f332fc0c83332ccccbf332
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cef033803ce30f3bc00e303cbc0f200fc8c0ce
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff3c3cc03c33c3fc00cf0c3fc30cf3c3
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1563847257
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c400f1c03c430f1300300031000c0c030c00330031
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f23fccbff32003c83f32c3cc8cf32f3ccb3f32
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ce00f3b03ce30f38c3f2f03c803f2c0fcbc3f2
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf3033fc0cf0c33c300fccf0cf3c3fcf0f300f
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1819847257
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13839c7800041d071e00010738e080003a0e38200010838e0800000032813b16000e6c4076000040c000000006018b600001803b100000a040000065382
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf08420ec07a807383b000f383a0ec003c1d083b000ee8420ec0038e707563b16000185c076007372e00010841c7807600055a2000e39baac80038003617
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60884766) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe639c21083a1083a138380018000), (unpackWindows 4 3 5 0x1d8762c0038000), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60884766) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2139847257
noncomputable def c26tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x76d90000df391d42800001405950a00000501000000003140401d400000a0c0000000000c01b64e000003005115000000c01b65400000a0c
noncomputable def c26tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1c5961c09b65b000007020000000c51c09b1c9000007021d44400037d4595110000df512472400001c09b64900000702
noncomputable def c26tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447333728837433) c26tllll c26tlllr
noncomputable def c26tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d40037d64600750000544a9b6540001512a6d96c000064c800007167161e6d96c00003038000049c5961e00001659c587800007d67161e
noncomputable def c26tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x76c031c6569b65b49c5995a6d96d6716656996d90df5a1526d96c0003652800070df5a1521db6437d68549b65b31c5995a
noncomputable def c26tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481946873878086) c26tllrl c26tllrr
noncomputable def c26tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1506117378) c26tlll c26tllr
noncomputable def c26tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b65b0037d95a6d96dc59c656801db7d67195a6d96df59c6569b65b5967195a0076c349c6569b65b0d27195a0076d659c656801db7167195a
noncomputable def c26tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x76dc59c599801db596716666d96d659c599801db0d2716666d96d2716599801db00c716666d96c031c5999b65b0d271666
noncomputable def c26tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2041347151462) c26tlrll c26tlrlr
noncomputable def c26tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e100349c6e65b64000c71b876d900349c6e65b6400d271b9b65b0037d6660076df59c5999b65b7d6716660076c00df599876d900031c6e
noncomputable def c26tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1db65271671b996d931c59c6e0001d271671b8000731c59c6e0001dc59671b876d971659c6e65b65c59671b876d931c59c6e
noncomputable def c26tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482002708241518) c26tlrrl c26tlrrr
noncomputable def c26tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481978837571174) c26tlrl c26tlrr
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481976948037978) c26tll c26tlr
noncomputable def c26trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1db7165997265b6437d671b9b65b000319726d96c00d265c800070df59c6e0001d671671b876d959c59c6e65b65671671b876d90df59c6e
noncomputable def c26trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6d96c37d665c9b65b59c599720076c37d665c9b65b49c599720076cc71665c9b65b31c599720076d271665c801db59c59972
noncomputable def c26trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481978837473650) c26trlll c26trllr
noncomputable def c26trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x196d9000009031c91c0000240d92470000090365b1c0000240c76d90d2716861e16c000349f9985b0000d27e0001c349c5a1996d90d271686
noncomputable def c26trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x65b64c7166d6c000731c59b5b1db64c7166d6d96d900001b331d4440000505d9511000014170001c0003505d96d90000db4b
noncomputable def c26trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447333728783887) c26trlrl c26trlrr
noncomputable def c26trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481976935043710) c26trll c26trlr
noncomputable def c26trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x196d90d271b5b1db64031c6d6d96d900c71b5b1db64349c6d6c76d959c59b5b1db6527166d6d96d949c59b5b0001d67166d6d96d959c59b5b
noncomputable def c26trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x65b65f59c6d6c00077d671b5b1db65f59c6d6c76d971671b5b1db65659c6d6d96d959671b5b0001dc59c6d6d96d971671b5b
noncomputable def c26trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31564700507) c26trrll c26trrlr
noncomputable def c26trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x196d971659b731db6400d26dcd96d900349b731db65c5966dcc76d900031b7365b6400df6d6c01e10037db5b6d98400df6d6d96d900031b73
noncomputable def c26trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x65b64000351fc76d90df59b7365b6437d66dcc76d959c59b7365b64c7166dcc76d949c59b7365b6527166dcd96d959c59b73
noncomputable def c26trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130675215014771) c26trrrl c26trrrr
noncomputable def c26trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130674383641435) c26trrl c26trrr
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31302458203) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447334966467694) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xdf7d671c59c59670349c00c7037d659c59271631c59c59600348000c0000c0000), (unpackWindows 18 3 6 0x6d98401e16d96c01db65b6476d96d95001d46544475116d925b1c92472596c76491c72470001c0000), c26t⟩
theorem c26tllll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tllll.values = true := by
  decide +kernel
theorem c26tlllr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlllr.values = true := by
  decide +kernel
theorem c26tlll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447333728837433) c26tllll c26tlllr (by decide +kernel) c26tllll_closed c26tlllr_closed
theorem c26tllrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tllrl.values = true := by
  decide +kernel
theorem c26tllrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tllrr.values = true := by
  decide +kernel
theorem c26tllr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481946873878086) c26tllrl c26tllrr (by decide +kernel) c26tllrl_closed c26tllrr_closed
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1506117378) c26tlll c26tllr (by decide +kernel) c26tlll_closed c26tllr_closed
theorem c26tlrll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrll.values = true := by
  decide +kernel
theorem c26tlrlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrlr.values = true := by
  decide +kernel
theorem c26tlrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2041347151462) c26tlrll c26tlrlr (by decide +kernel) c26tlrll_closed c26tlrlr_closed
theorem c26tlrrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrrl.values = true := by
  decide +kernel
theorem c26tlrrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrrr.values = true := by
  decide +kernel
theorem c26tlrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482002708241518) c26tlrrl c26tlrrr (by decide +kernel) c26tlrrl_closed c26tlrrr_closed
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481978837571174) c26tlrl c26tlrr (by decide +kernel) c26tlrl_closed c26tlrr_closed
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481976948037978) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trlll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trlll.values = true := by
  decide +kernel
theorem c26trllr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trllr.values = true := by
  decide +kernel
theorem c26trll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481978837473650) c26trlll c26trllr (by decide +kernel) c26trlll_closed c26trllr_closed
theorem c26trlrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trlrl.values = true := by
  decide +kernel
theorem c26trlrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trlrr.values = true := by
  decide +kernel
theorem c26trlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447333728783887) c26trlrl c26trlrr (by decide +kernel) c26trlrl_closed c26trlrr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481976935043710) c26trll c26trlr (by decide +kernel) c26trll_closed c26trlr_closed
theorem c26trrll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrll.values = true := by
  decide +kernel
theorem c26trrlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrlr.values = true := by
  decide +kernel
theorem c26trrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31564700507) c26trrll c26trrlr (by decide +kernel) c26trrll_closed c26trrlr_closed
theorem c26trrrl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrrl.values = true := by
  decide +kernel
theorem c26trrrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrrr.values = true := by
  decide +kernel
theorem c26trrr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130675215014771) c26trrrl c26trrrr (by decide +kernel) c26trrrl_closed c26trrrr_closed
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130674383641435) c26trrl c26trrr (by decide +kernel) c26trrl_closed c26trrr_closed
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31302458203) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447334966467694) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 2203847257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff32ffcc83f32cc3c40f32cfccb0031003c4c00c000c0c030f003030f1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cffcfcf300f0c33fc3ce0cfcc03cef03c803f230f38f3f3
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2459847257
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x138b9c7800045d171e00011738e080003a2e382000118b8e0800000032813b16000e6c4076000040c000000006018b600001803b100000a040000065382
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf18c62ec07a80738bb000f38ba2ec003c5d18bb000ee8c62ec0038e717563b16000185c076007372e000118c5c7807600055a2000e39baac80038003617
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61019934) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe639c6318ba318ba338b80018000), (unpackWindows 4 3 5 0x1d8762c0038000), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61019934) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1503047257
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c730f1303cb0031000c0c0303003000f1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f300f0c33c3f0300f38c3ce03c0f3f03
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1567047257
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fcb00f2cc3c400f2303cb00f1c00c400f1300300030300c0000c000c430f1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33f00cf0c33f300f30f0c300f0033c03c30fc0f3f03c3c0f03ce30f380f0333c0f03c3
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1695047257
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x735d9ae6b200d70079ac8735c01e6b200d766b9ac801dc0001430077664850c00000000601cd7000018000019920600000665a81c
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee6d735cb9001a3cd72e4ee68f35cb9001b5cd72e4ee55732ba10000000ca0400049032813b943ccae84ee68003cb9
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394369) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66576c201dc01e64d800066b993601dd9ae64d807700056aa00215ccafa4000006538200008194e0807766576aa
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee6d73275f001a3cc9d7cee68f3275f001b5cc9d7c0038f32d3b3b9a0001c5c0038003717000f240dc5c003d732d3b
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91431939) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163420137) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x335c8079ae6a3cd6b990f32cc91240c0018000), (unpackWindows 5 3 5 0xee3b9a00340038000), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394369) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91431939) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163420137) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1823047257
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1284a078000006538200012820e080005a083823b940000a04000000328100000000601cd7000018001dc0001430ee68003ab9
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3ac2cec0038003717000f094248c003c2d09230001094100c00042d04030001585a07807700056aa01dc01d60d8ee68000717
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94447646) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x561600eb684a50942d01d6109400018000), (unpackWindows 4 3 5 0x1dc77340038000), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94447646) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2143047257
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f23cfcbc0f2cc3c4c0f200fcb0031003c4c00c000c0c030f003030f1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfffccf300f0c33c3f33cfccfc3ce00f38c3ce03cccff33
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2207047257
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f3bc0f2cc3c4c0f200fcb0031003c4c00c000c0c030f003030f1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cffcfcf300f0c33fff330cfcf3f3303ccc3f333fcccf3f3
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2463047257
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf0ccef440000065382000e3bcef4400000032813b9a000eee4003cef3bd101e9786670007a5e779c001e999de700077000050c00000000601cd7000018001e801de700ee50000281
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf0cc289c0038ef0cbb000e3bc289cee68000717000e000dc5c003cef0a2700013bc120c07700056aa01dc01de0d8000667781e00019824e080005e7781e000178660780004330483
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98603906) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc3399def3b807786673bcc779c3309de03bc00018000), (unpackWindows 4 3 5 0x1dc77340038000), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98603906) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1320679257
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3c4ccdf3340f1c3c700c00c303000c4cf1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffec03cc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1320711257
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fcbccdf3c4ccd03c80f1c3c700c00c303000c4cf1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fffecff8ffe303cf3efcf833e3fcbff2ccf83fe
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1320759257
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f3c4cfdf3f40f1c3c700c00c303000c4cf1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 1387847257
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f2f3c7c32c3c80f1c3c700c00c303000c4cf1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc03303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1451847257
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf1f0cb0f2c3c703103c700c00c303000c4cf1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fffef00fc0fcffbcfe0ffbc3e3fcbff233f8ffe
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1515847257
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cb032f0cb0f233c40f1c3c700c00c303000c7cf1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8c03303c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
