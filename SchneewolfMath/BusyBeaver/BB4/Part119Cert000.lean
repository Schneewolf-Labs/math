import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c0M : Machine 4 := unpackMachine4 426249397
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003300803e000c0c100c0c3000300cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 426249537
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cf00fc00f000c0c30f0c0cf0
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf073fc03070fc00f303c03f03fc
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8c02f008fcd3337ccd0f37fcd
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefffbcfef0f80fe33f83fe
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 11946273217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8003c00c0cd00c0c300304c02
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1706289217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa2e000674c4045cecfa415c34044ecb40004ecf2010008044ecb48b80019d31a2e089d9fa17060000ca022e089d9fa00458008998000000006000002276790869600226600000003201
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b8000864fa2e0002193c8b300004035d16044e16970d00005e6d2cc000100c8ba22765bea2e889d96f8002000058e01160000c0a1a58000302000889d96f8045811385a
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599286868545) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x44ec044c0040000), (unpackWindows 10 3 5 0x170d517422e945c08b8434b5d16022c0020000), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599286868545) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 2986289217
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0800230080cdc304cc1c3343013cc00010cc0030c0c0c30ccc00c1
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3f0c3cc0c0c3003f003ccf8003c0f80c2330803e0cf8303
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 4266289217
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf023008302c334cc1033400203073303cc0c3000c30300cc30c1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30fc30f303030c00fc00f33e000f03e330803e0cf8303
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 5546289217
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c080cdc304cc1c3373303cc0c3000c30300cc00c1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30fcc0c0c3c30c003c00c33e00fb03eccf8303
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 8106289217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f00300f833ecc0cf020334c023cc003030c03300304cc2
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 9386289217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c0203370c133070cd30073303cc0c3000c30300cc00c1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30f030c303cc0f0c3000c33eccf803e3c08cc2c0fb003
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 10666289217
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f00300f833ecc0cf020334c023cc003030c03300304cc2
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14506289217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x91d56cb400056cf20100080456cb572680198e85c9b98c63a172683318e80000000c804045833aac8011718eab20045e63aac801160022a60000000018000008ad9e400006ab67905c9a0003281726c6318e8
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22e40ce9b5c8b9463a6d722e598e9b5c8b3000040301171d56568045e75595a22e40021b5c0026ab65be0008000163800222b65be22e400674d48b94631d3522e598c74d48b90331d3501160000c08045811595a
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 645225261) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x19d663a8c74006755b22b6ceab1d5408a8331cc6318c40040000), (unpackWindows 4 3 5 0x22e4022c0020000), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 645225261) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 15786289217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0b00230080cdc304cc1c334f013cc0c010cc0030c0c0c30ccc00c1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cff0c3cc0c0c300ff003ccf8003c0fb0c2330803e0cf8303
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 17066289217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd300b0c133040cdccc0f3000c0c300cc00c1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff303c30f03f0cfb33e330803ec0fb003
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 20906289217
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080c103343cd3cc0cf000c0c300cc0ff0
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033f0803e0cfb0c3
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 22186289217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd300b0c133040cdccc0f3000c0c300cc00c1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff303c30f03f0cfb33e330803ec0fb003
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 23466289217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff0c3c0ff00300f833ecc0cf020334c023cc003030c03300304cc2
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1706297217
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200fb00303040cd00c0c300c04c02
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 11946297217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003c0c200f800303040cd00c0c300c04c02
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 14506297217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200fb00303040cd00c0c300c04c02
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1706305217
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307f3003c00c10cc333000c0c30f0c0f30
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080cdf3043c1cf070cd
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00fb03e30f8cc2cc08f02fc0bcc2
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f030f0c3c03f0033cfbf3e03fb303
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14506305217
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4583309d05e9a00673017a68339cc05e9b9ce730000022709b80000000060004580089985e9a000328000042709b8
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1160000c088bd0339e3522f59ce78d40026613b2d0000000c8040004e132010008044ecb48bd0019e35
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18764466640) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1179cf29a800242705ce01160cf29a8045e613d42000089d9c4800042767120116044f50800222705ce
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22e99ce61cc8ba001987322e80ce61cc007011385b22f40021b3c8bd03306cf22f59cc1b3c007661385b
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597805761539) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce419c8019cc26044f398033084e089c00040000), (unpackWindows 4 3 5 0x22f4022c0020000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18764466640) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597805761539) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 426313217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30020030400cd033343c30000c03030030c03330
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc300c0cc3033030cc0030cc08003e030f8cc03
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 426329537
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c300fc0cfc
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0030ff8cfef3f8ffef0f803e30f8c0233f7cfdf0080fe
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 11946353217
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f03f4c0200c0c30030403e
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 426369237
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff000300cc0fc33f000c0c30f0c0ff0
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc103070c1cf30fccff303c1
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c02f00803ecff4ffd33f7cfd0ff7ffd
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 426369257
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd0f07fcc03040fd0f30ff0ffc3c3000c0c300fc0fcc
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033ffbffef3f80fe33f83fe30fbc0200fbffdcff4ffd300bc3e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 426369277
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3fc3ff00f303f000c0c30f0c33f0
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3f07fc103f43c1ff300c1c3073c1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e300bc0200f8ffdf3f43fdcff7ffd
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 426369437
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c103f7ffc0ff0ffc0307c3c33f3c3000c0c300fc3cfc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00c3fe33fbcfe3ff8c3ef0fbc02f3f4c0200f80fe
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 426369457
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff40fd03043c133f43fc3ff3c3000c0c300fc3ffc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f3f83fe3ffbc3e03f803e300bc0230f8cfe
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 426369477
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03043c103f43fc3ff3c3000c0c300fc3ffc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 426369537
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03043c103f43fc3ff3c3000c0c300fc3ffc
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 426369557
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd03043c133f43fc3ff3c3000c0c300fc3ffc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00c3fe33fbcfe3ff8c3ef0fbc02fff4c0200f80fe
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 426369577
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5c5600034880458000302000800016388b88113bad00013bbc8040020113badcb62044eeb5b1580089e8ce5a89deb1171580089e8011689deb100000000180000089dde400458008998265a89deb100000003201
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22bd0000403ce5a044e3788b300004030116044e37899ca2776d6ce7289ddb5899681138decb62002173800222775be22e2002173899ccef5cb600093bd72b804ccef5cb6ce733bd72d804ca2776d6
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861197237538) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x44ee044c0040000), (unpackWindows 12 3 5 0xce724ce404ce5b122e39cb4996b62b5c56022c0020000), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861197237538) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 426377217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03043c100c0c30f0c00fd
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fcfe0ff8ffef0f80fef00803e30f8cfe
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 11946385217
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c020cc0800fd033f430020f0c03330000c03030030c000c1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc0c33330c00cf3300c0303000f80c3e3000cc303
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2986393217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6da085e1735b6861785cd0008044ead40022f13ab56da00021734046e1789d80000000c8040468008998000000006000004eae180011a85e276000055c3201
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8db0113857236cbc4e15c0006275713236c042f10c8db2f0bc43011b89d6ce88d3000040300080001a380024eae68e011a89d6ce80002275713
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18924700418) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x185e10bc627544eabc4c089ceae5e16042c0040000), (unpackWindows 4 3 5 0x236c02340020000), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18924700418) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 4266393217
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1360c8068e5c6768d00000000c8068e580088d000000000600000466c18001160022260045c6768d0
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11688ce8c8002466c58ea396000288804580003025d1c04466b40024ed19ad5d1d3b466b4002000058e
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537991597) c36tll c36tlr
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72e93b45d3dcba011174f22e93b45d3dcba5a33b3b72e888cecec8ba5a33b3b22e80445d3c0005a3361372e8000100c0002233613a39768ce96974700085c65d1d19d971a8e5a233a5a22cc000100c8ba2233b3b
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18750847538) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8ced68cd119ced1022319b00040000), (unpackWindows 7 3 5 0xe5d08ba2e8ea396022c0020000), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537991597) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18750847538) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 5546393217
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55c32010008044eab4045ceae9d8b7173aba76000000032015da000636c17684eb8db0000000006000004eae18001160022662dc580089d8
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11689d6ce80458000302000800016380024eae58ee2ec0c6f9048bb571be410009574eab576e55d3aad22ec0c6f9078bb571be41
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610076994221) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d060000c23b41889d70ef8bb0000403000089d5c4c0003a757135db800617b976e4eb85eeb7160002d8adc5a275b62b716e9d6d888b30000403
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe2ece9d5dcc8bb2275773e2ec89d5dcc8bb3a75773e2ec044e15c8bb55d38575da0002193d7684eae64f22ec044e15f8bb55d3857
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094048365627) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18717563706) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4eb80030e9d513ad5d302273ab80040000), (unpackWindows 8 3 5 0x5db9c5d88bb2ed0b716022c0020000), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610076994221) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094048365627) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18717563706) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 8106393217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23cc00c100c0c300cc00fd
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c30cfb003cc0f3c3
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 9386393217
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2d841b48f6cb400006d20c40100011b48f6cb4b6185db797802d860001e5e00b6183db797800000000031005840b5db48f606102cf6d23d80010b5db48f600042c00085c6000000000030000000f6d20c0000005db483000042cf6d23d81840b00021770
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x10f6d22c38010b000006020001000002c3842d86d23188110b60020c620502d80083188140b61b48c6204010b217518710042d23d461c5840b48f5187110b61b7974184b6100085db2d10b600797418502d801e5d06140b61b7974185840b21751871
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17188641581) c39tll c39tlr
noncomputable def c39trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x10b180000200d840b48f6dc7a6102c85db71e8b6105db78b5e2d840001e2d78b6103db78b5e6102c000071e842d80085e05210b61b48f814902d86d23e0520042d23db7128b618000220322d860f6d280c8b6185db4a0320042c85db712902d80085e052
noncomputable def c39trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x40b70021751bd02dc6d23d46f10b70021751bcb62000020c5f6188123db792d86202176de4b10b71b48f51bc42d82176d24310b6123db490d02d848f6d2432d880f6d230fc000048f6d2130000085db484d862000001e232d88176d230fd02d82176d243
noncomputable def c39tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284618892773379) c39trl c39trr
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18751982350) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x176de3db78001e2176d23db0085d76d23db49b48f000200000), (unpackWindows 8 3 6 0x2d86102d810b60b6106102c010b000100000), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17188641581) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39trl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trl.values = true := by
  decide +kernel
theorem c39trr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39trr.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284618892773379) c39trl c39trr (by decide +kernel) c39trl_closed c39trr_closed
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18751982350) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 10666393217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23cc00c100c0c300cc00fd
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c30cfb003cc0f3c3
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15786393217
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc0ff03cf833c2000f8c003003f40cc1cc0f40f30000c03030003043002
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 17066393217
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20113aadc456002278000000032010001560c806ef580089e0000000006000004eac180011600226636f580089e0
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31158000c2200093ab163aef58000c22dbd600030880458000302ddde044eab71b78113aad5e22044eab4002000058e
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261894572717) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b30000403ddee044df5b1bb81137d65e36044df5978880085cebdde002173b77780085cec6de002173af7b81137d6
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f0044e35d78da275bbf22f089d771f77ba275bbf8af0000100c0002275613bdee89d6eff1bba275bbf
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2112050168835) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18692398130) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x227502273ab00040000), (unpackWindows 15 3 5 0xbc6c8bc6377ddef7bdd788e36fdddf7bbf115edebbbd6022c0020000), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261894572717) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2112050168835) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18692398130) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 20906393217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc203f43fd3008cf03fc033000c0c303cc00c1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fcc0f0c300f833ec00c3c3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 23466393217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23cc00c100c0c300cc00fd
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffc30c3c30cfb003cc0f3c3
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 8298241217
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc033008030030403e
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 9578241217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc030008c0200c0001030403e
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14698289217
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c9a01c63e17268e318f801360023b60045f63eac801160efab2172680038f8011638fab217268000ea0011601fab200007ab879000000000601726800018000008ef9e40045c63eac8
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b90003f3522e401c7cd400247d5c2d0001df3c8040020fd5c2d0009df570b5726811d8f80000000c805726a3b18f85c9bd8c63e172683b18f85c9a00763e0000570f201
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590956333304) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x458fd596201171f5658800203be5be000800016380027ab85be00088ef96f88b9001df3500080477db48b903b1f3522e518c7cd48b97631f3522e48ec7cd40458000302
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b900006f722e40021bdc8b903be6d722e518f9b5c8b9763e6d722e48ef9b5c0020116daf22e401f9b5c8b30000403011600765e8045811d97a01160022c6c8b90e3e6d7
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18781919586) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599431257909) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x23be077dd8fa31f0e3e00fc047400efab8efab1f547eaa3b10763d8c63188e3100e200200018000), (unpackWindows 4 3 5 0x22e4022c0020000), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590956333304) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18781919586) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599431257909) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14698297217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c200fb00303040cd00c0c300c04c02
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14698305217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f800030cc083c0200c08003e0333400c1003343c30000c030300ccc03002
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cc30030cc0c33330c030330c0ccc030c00c0c030f00c3303
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14698377217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803efff43fd3ff4c0233f43c103f7c3000c0c300307cfd
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc03c00cc0300fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14698393217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf80c3e0c0083c020fc0800c1003f43c30000c030300fcc00cfd
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0fc0c03c330f0c3c0303c0c0c033000c30033300ccf03
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 21098241237
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00803c10c00800cc000c000f00003000c1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf003000ffc0030c0f800fe3000c3003
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 21098241277
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003000ffc003003f8c0030c00c003e0c008f002003040030003c000cc00f04303e
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21098241297
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003000ffc003003f8c0030c00c003e0c008f002003040030003c000cc00f04303e
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 21098241357
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc200f0430023c0080301000c000f00033000c1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf003000ffc0030c0f800fe3000c3003
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 21098241377
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc020c008f0020f00800c1000c000f00033003c1
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0030f0f800fe0000c303e0cc08f302000f80c3e
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3030f00cfc0300c0ccc030c00cf0030300fcc03
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f000fc303f030fcc0c30cc0cf3030030fc0c3
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21098241397
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc020c008f0020f00800c1000c000f00033003c1
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c00fe0000c0c3e3cc08003e0c0f83c3e
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3030f00cfc0300c0ccc030c00cf0030300fcc03
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030ffc0c30cc0cf3033030c003f
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21098241477
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203043c13008cfc00c00f003f3cfc
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00c03f30ff00330fbc3e03f8c03
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 21098241497
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203043c13008cfc00c00f003f3cfc
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0330f80fec00fc03
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 21098241537
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc03c00cc0300fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 21098241557
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003000ffc003003f8c0030c00c003e0c008f002003040030003c000fc00f04303e
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 21098241577
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0f08c02f00803e0304cfcf3f03f000c00f003f03c1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc3ff00c03ff0ffffec00c3fe33fbcfe3ff8c03
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21098241597
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc020c008f0020f00800c1000c000f0003f003c1
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c003003f800033000c0c3e3fc08003e0c0f83c3e
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf033f00c0f0333c0fcc033c00c0c033300c3c03
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030ffc3c33fc0c03c330f0c003f
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 22378241217
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc033008030030403e
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 746249537
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c003c00c0c3003c00c1
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f80fec3fbc0203370cd300803e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 21226273217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c3c00c100c0c3003c30c1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fb0fec0cc03ec334c02f008c3e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 3306289217
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000130cc03330cccc00330000c03030cc0c30330
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03373cc100334ccc1c03040cc1c33043cc1
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30830c2cc3080002033370ccd333343002
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3cc0333003cc33e000f8033ec0cf80033
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 4586289217
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03043330cccc000c100cc30330000c03030cc0c0c330
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334c0cd033370ccdcf30400cdc3304ccc10f30700cd
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3080cc2c33083cc2c030830c2c000830020030b30c2
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0003cc00f00c3c003300cfb033e30cf8c033
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 8426289217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23193a2d0009664e8b40004e8f20101163b32700000000320122cc000ec9404580769980116c6327000003274790000000006016648000180000169d1e40045d98c9c0
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e03b3193c8b8007664f22cc000120c8b8318c64f22e1663193c045b1938520117664e14800232745be01160000c08002000058e000969d16f80458ed3852
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552417837) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1dad3a32741da7664d8c98eccb318c6300018000), (unpackWindows 4 3 5 0x11645980020000), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552417837) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 10986289217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22ec01c75d40020f55c2d00091d570b4000570f2015dbb18c63a0000000320122cc000f49576e80718e8011718eab6176e80038e8011601eaa600000000180599200006000006ab8790011638eab6176e8e318e8
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8b9463a65722e401e995c8b90e3a65722ec38ebacc8b3000048322ec01ebacc8bb463aeb301163d565880458f4cb4a01171d32d28002000058e22ed18c75d404580003020009aae16f8045c755962
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599968128373) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e871d007ad5711d547aac6311c6201c40018000), (unpackWindows 5 3 5 0x1176011645980020000), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599968128373) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 14826289217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15b3c8048b30003c255c9b18c63a172680718e85c9a38c63a00000003201011718eab200458078a98011638eab2000062b67900000000060166480001800001aad9e4172680038e0
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22e438e9b5c8b9463a6d722cc000120c0458f1595a01171d565688b900786d700098ad96f80458000302000800016388b90e31d3500091d56cb48b90071d3522e518c74d40026ab65be
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552688429) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8c7438e803c6ab6c56d1d5478ac6311c6201c40018000), (unpackWindows 5 3 5 0x1172011645980020000), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552688429) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 16106289217
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300130cc03330cccc00330000c03030cc0c30330
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd0f3073cc1003370cc1c030730c103304ccc1
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc2cc00830c2cc308c002033370ccd333343002
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33fc00ccc033300ff033e000f8c03e00cf8c33e
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 17386289217
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333340cc1303340ccd0ccc33330000c3303000cc000c1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc033e300ccc03f0f30b3cc2cc00830c2cc308003e
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 21226289217
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0333403cd033043ff000304c0cd0f3c00f300c3c00330000c330300ccc033f0
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc03f30cfcc0ff03cf8003e00cf833c20c3083cc20ff08c033
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 22506289217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd033343cc1cc3040cc1cf3073330003040330000c330300ccc030c1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f30cfcc33e300f8033e300cc3cc2cf30830c20c00b3002cc308003e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 23786289217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc033300fc003e0c3083cc200cf80ccd03304c0cd0ccc00030cc0c00330003043002
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2026297217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 3306297217
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c300007301
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c20008c02030803e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 4586297217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c20008c02030803e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 5866297217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cf0c230080c200f80cd03070c1cc0403030c03013c070cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 8426297217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c30430100c303030c3301
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03ec0cf0c2c334c02030803e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 9706297217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8033c0cc0c2c334002300b0c2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
