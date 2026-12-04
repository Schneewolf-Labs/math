import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c0M : Machine 4 := unpackMachine4 67043257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303040320cc800100c000c0c30301
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 73443277
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3003833203c830e03040010c0430c00c000c0330032
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 79843277
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c000e0000c0cc3003040332000c0030c0033000f2
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 102259277
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040cc000430133c000c00c0c303cc030c
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c03e0cf80c300c83320c340cd0f340f2
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 102291277
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21c39d9b400874ecda44021c01d9b400870003a4400000000601d458000180001001928700870ecda44
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43a801cecb4000000320143a8000ecb5d45ce739d87516000e761d4580739d8751639ce76000459b8a6c
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36321060560) c4tll c4tlr
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1166c5d4c000371b403001001c5d4c08a4ecd8e243a939d96d808a0ecd8e20000321d00d0ea00765b60228000e24800059b8da200000190e090ea4e73b2d00103b370e40044ecdc3943a800016390ea0e765b6
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1162340678445) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb37139d873b00769ce639cc039cecd1d9a01900018000), (unpackWindows 4 3 5 0x43a804380040000), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36321060560) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1162340678445) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 102299277
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad0ecca64d69c01da9134e70003a4c00343b329900870003a4400000000601d458000180001001928701a70076a44
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x73a80001638000006438243a8000163808700766510000000c8050ea0003b2d73a8000ecb74e70076651
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688587119204) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1666748f4ea00039da0000321d00c1a70ecccba06a801da2cb5aa00768b200103b332eb5a70ecccba
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd69c01cdd4f5ad0ed1753069c01cdd4c00d0ed175306b566674ef5ad5999d3b001001c5d4c1ad0ed1753
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3583614267) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37044107410) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761d9801900018000), (unpackWindows 11 3 5 0x1ad681ad001a73a887535a7034ed39c04380040000), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688587119204) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3583614267) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37044107410) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 102307277
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc300f0c0332003c8003e0033000c1000c0303000c3000cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 102315277
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c70073a44739c00028700040064a1c021c000e9128d70000a1c00000000601d468000180751a0001431ae70000a1c
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aea0000382021c01cf0e41c70073c39a3540000e090ea0003b35e39c000e76000e0e78a6c0000000c8078ea0003b35
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1161520232920) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f1be23e3a8000db381ca00738e20000321d00c0040e78dba00000190e090ea000068e0228000e24800e0e78dba
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13c6f9cc0870076753071c01d9d4c0040071753a35c001dd4dae70007753739c001dd4c00e0e71753
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011789555499) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986959246210) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7800e601900018000), (unpackWindows 11 3 5 0x738ea21d4071ce739ae751ae021cea340040000), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1161520232920) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011789555499) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986959246210) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 102371277
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x751776ddb2008700776d05c9601ddb21d4580776c85c9776ddb200870003a44021c3bb6911d4580001800000000060172580001800010019287008736eda44
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43a8000eeb64b90eedbad0000000c8064b90003bada2e4000eeb5725b6ed95c7516dbb65717258eed95c5c96000e571d45800395c75163bb65700045db8a6c
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36337055440) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x228000e2480005db8da292e4000163a8b9000058e43a800016380040eedc390010dbb70e68b936edbad43a83bb6eb64b936edbad43a8dbb6eb40000064382
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x40071753001176c5d4c08a36ed8e20000321d00c000371b403a2e576dd6d90ea5db75b6a2e401dd6d90ea00775b692e576dd6d808a0eed8e2
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523562210742) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798455282605) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb7176dc03bb6ed1dda01900018000), (unpackWindows 8 3 5 0x43a945ca4b9010e7516b92c0040000), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36337055440) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523562210742) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798455282605) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 102379277
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x220000ed32d580000b1c00100192c721080000b1c00000000602166800018085aa0001432b080000b1c
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x842c0000e081c80079759b5540000e0b90b0003cb500383cbadb00000003201442c000f2d40880079759
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 122407066444) c9tll c9tlr
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1976f9cc004007385b00383cce16eb08000785b85aa001e0ae108000785bb560001e16c0000c8740300383cbb70b90b0003ae6072c01e66e80000064382442c0001a3808b000399200103cbb70800065dbe23
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957890290562) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5c01900018000), (unpackWindows 11 3 5 0x7390b221685aa0e42d585610842004400040000), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 122407066444) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957890290562) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 102387277
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc0330030cc0c30c30cc0030c00c000c0303000030300c
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332c0cc80032c00c8c032c030400fdc0f30c3cc0030700fd
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c33030c00fec03f800c3c0fc8c3f2003cb00f200fc8003e
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc30ff0cc3c303f0f0fc30f30c03c30330f0cc33330f03c3
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 102395277
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc300f0c0332003c8003e0033000c1000c0303000c3000fd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 105443277
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30cf80c303c80320cc803e0304c013c0430c00c000c0330cc1
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 7788643277
noncomputable def c13tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330f3033cc3cf3030cc3c330000c00330c0cc00f30
noncomputable def c13tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c03c330f0c33c30f30c30c33c30c0cc33f30c
noncomputable def c13tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c13tllll c13tlllr
noncomputable def c13tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccccf03300cccc333300cc3fc33ff0c00330c0cc
noncomputable def c13tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1c3f30cfccf3f33c3cc00f3303cc30f300fcc
noncomputable def c13tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c13tllrl c13tllrr
noncomputable def c13tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c13tlll c13tllr
noncomputable def c13tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cbfcc10c0c8f032f33043cc1033070cc133304fcc1
noncomputable def c13tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2fccc800f2c03c83332c0cc8c332f0cc8f332
noncomputable def c13tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c13tlrll c13tlrlr
noncomputable def c13tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2333cbccf20f3c80cf20c3c8f0f2fc3cb0cf2
noncomputable def c13tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff23cfcbf3f203fcbc3f200fcb03f230fc833f2
noncomputable def c13tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c13tlrrl c13tlrrr
noncomputable def c13tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c13tlrl c13tlrr
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c13tll c13tlr
noncomputable def c13trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf8303e3c0fbf03efffc8003ef3fc83ff23ffcb003e
noncomputable def c13trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe0fcf8ff3effcf80f3e0ccf8f33efccfb0f3e
noncomputable def c13trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c13trlll c13trllr
noncomputable def c13trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe0f3f8fcfeff3f80cfe0c3f8f0fefc3fb0cfe
noncomputable def c13trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc30fff8fffeffff80ffe0cff8f3fefcffb0ffe
noncomputable def c13trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c13trlrl c13trlrr
noncomputable def c13trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c13trll c13trlr
noncomputable def c13trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c300f0f03c330f0cfcc33330fccc30f30ffcc3
noncomputable def c13trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc3f3f0c3fc33ff0f0fc33cf0ff3c303f0ccfc3
noncomputable def c13trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c13trrll c13trrlr
noncomputable def c13trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfc333c3ccf3f33ff0cfc033c30cf3c33c0ccf
noncomputable def c13trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcfc3f3c3fcf3ff3ff3cfc0f3c33cf3cf3c0fcf
noncomputable def c13trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c13trrrl c13trrrr
noncomputable def c13trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c13trrl c13trrr
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3c3f0cc00), c13t⟩
theorem c13tllll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tllll.values = true := by
  decide +kernel
theorem c13tlllr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlllr.values = true := by
  decide +kernel
theorem c13tlll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c13tllll c13tlllr (by decide +kernel) c13tllll_closed c13tlllr_closed
theorem c13tllrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tllrl.values = true := by
  decide +kernel
theorem c13tllrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tllrr.values = true := by
  decide +kernel
theorem c13tllr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c13tllrl c13tllrr (by decide +kernel) c13tllrl_closed c13tllrr_closed
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c13tlll c13tllr (by decide +kernel) c13tlll_closed c13tllr_closed
theorem c13tlrll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrll.values = true := by
  decide +kernel
theorem c13tlrlr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrlr.values = true := by
  decide +kernel
theorem c13tlrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c13tlrll c13tlrlr (by decide +kernel) c13tlrll_closed c13tlrlr_closed
theorem c13tlrrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrrl.values = true := by
  decide +kernel
theorem c13tlrrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrrr.values = true := by
  decide +kernel
theorem c13tlrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c13tlrrl c13tlrrr (by decide +kernel) c13tlrrl_closed c13tlrrr_closed
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c13tlrl c13tlrr (by decide +kernel) c13tlrl_closed c13tlrr_closed
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trlll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trlll.values = true := by
  decide +kernel
theorem c13trllr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trllr.values = true := by
  decide +kernel
theorem c13trll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c13trlll c13trllr (by decide +kernel) c13trlll_closed c13trllr_closed
theorem c13trlrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trlrl.values = true := by
  decide +kernel
theorem c13trlrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trlrr.values = true := by
  decide +kernel
theorem c13trlr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c13trlrl c13trlrr (by decide +kernel) c13trlrl_closed c13trlrr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c13trll c13trlr (by decide +kernel) c13trll_closed c13trlr_closed
theorem c13trrll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrll.values = true := by
  decide +kernel
theorem c13trrlr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrlr.values = true := by
  decide +kernel
theorem c13trrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c13trrll c13trrlr (by decide +kernel) c13trrll_closed c13trrlr_closed
theorem c13trrrl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrrl.values = true := by
  decide +kernel
theorem c13trrrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrrr.values = true := by
  decide +kernel
theorem c13trrr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c13trrrl c13trrrr (by decide +kernel) c13trrrl_closed c13trrrr_closed
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c13trrl c13trrr (by decide +kernel) c13trrl_closed c13trrr_closed
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 9068643277
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34e7000797400347b325901ad1ecc964d6b47b325901a700f694400000000600004006491c021c000e5135a700f6944
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a900f68b243a40001638089000389273a40002a79d2a8000382021c03d99274e700f664974960000e080000064382
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd5999d3b0001666748d0e90007b2f73a4001ecbf4e90007eda00107b332e81a71ecccbad69c7b332e80000c87403
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ce90007b57069c03f5d2f5a700fd74b43a4001ed5c1ad1ed174bd6b566674ec004007174b00347b45d2f5ad1ed174b
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115252763963) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687498868914) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b1ecc000e01900018000), (unpackWindows 11 3 5 0x1ad681ad001a73a4874b5a7034ed39c04380040000), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115252763963) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687498868914) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 20588643277
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x176b00f9b7c001196ea5d1d2580f9b7c92ec03e6df00871f2d94400000000600004006491c021c000e51008700f96c8
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x224000e248000006438243a400016397fa80003820000000c8040041f2dd3974960000e0adfa8000382
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121100069756) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5ac001ff9a4bb0007fe65dac001ff990e900f95b65dbe0002a7ad6f8000a9e000196eba89d258007fe6
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5be001f35e4bf8007cd75dbe001f35c004007174b0000321d00c000375d40343a4001f2bc00465b174b
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36808349930) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2525306555038) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e807c9f2d000e01900018000), (unpackWindows 11 3 5 0x16b7d76fc97fb5acbb5a4bb21d2021ce92c0040000), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121100069756) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36808349930) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2525306555038) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 111843277
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c33000c000c0c03000030c00c
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb003200cc830c1c033000c1c03040032
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030c30030030c033e003cb00f2000fb033e
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0c03c3c0f0cccc30c30c0cc3c330c3cc3
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 67043297
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c00030030c00c1000c0000c00c300332
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 67059437
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0320cc80cd003430d0f343010cf000133c003030c0f3000f00c1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 70267437
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3380cc300f34033200038033c0030430f0000c03030000f000cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 73467437
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c00ce0030c033200f34003200038000d0000400c1000f000300c0c030f000cf000cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 86267437
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380ce0cc80cd0f3400e0cf0cf000f033000c0c303cc00c1
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 89467437
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0433c0004cf000c0c303cc003c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e033833203343cd00c800e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 92667437
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380ce0cc83cd00c800e030403c0cf0f3000c0c3033c00cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 95867437
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03043f03fc003c3cc00f000c0c300cc0cf0
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c3ce000c303003830e03343cd0cc80ce
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 118267437
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0fc0ff000f00f000c0c303cc0cf0
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf80fe0ff83320f040cd0f3403e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 121467437
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0fe0ff803e03343cd0cc833e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1347075437
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf303c3fc3cf00fc3ff003c0f30fcc3c3000c0c300cc0cf0
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304ffcf3f03fcfff3f3c03f333cf0f033c3cf0cfc
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc83323f37fcdcccbccd0f370cdcf040cd33373cd
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3cccf033f0cff33f00f0c3fcc3c30ccc3003f30f
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2627075437
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f303c30f3ff00fc0ff000f0cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x343c1cf040c10004301c304ffcf3f03fc03f333c3cf3f3c33f3ffc
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccb3323ccb032ff340320ccb3cdf3343cdc33430dcc340cd3334fcd
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3fccf0f3f0cfcc3c0cf333f00f0f0c00f330c303030f0c3f30c30f
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 5187075437
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf303c3fc3cf00fc3ff003c0f30fcc3c3000c0c300cc0cf0
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3043c1fff03fc3ff00c133f3f3c03f333cf0f033c3cf3cfc
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3033cc8332cccbf323f343cdcf34ccd03370cdf337fcd
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf333c0cfc33fccf0c3c00fc03fcc3c30ccc30f0f30f
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 7747075437
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cc80cd0f340c30cf0cf000f033000c0c303cc00c1
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 9027075437
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0433c0004cf000c0c303cc003c
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c33203343cd00c80c3
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 10307075437
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cc83cd00c80c3030403c0cf0f3000c0c3033c00cd
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 11587075437
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03043f03fc003c3cc00f000c0c300cc0cf0
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf000c30303343cd0cc80c3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 20547075437
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0fc0ff000f00f000c0c303cc0cf0
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc3320f040cd0f340c3
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 21827075437
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc0c303343cd0cc803f
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 67091437
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332030c0cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 67099437
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80c30f340c103340320cf0ff000f0f3000c0c3033c0301
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 67107437
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80c303040cd0f34ff000f0f3000c0c3033c033c
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 67115437
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c3320c0c0cd03043c10f3403c0fc0ff003c003030c0f3033c033c
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 70339437
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c30f033c333000c303030c0f30
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f307c013fc003c0cf3f01
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4f3dff04c3df0f7f3d
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0efff4332303830e
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 86339437
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x307cc1f007c3c0cf3f0100f3f3033c3c3000c0c303cc0c3c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e030fc0e0cc8c0e3c38cfdf3f7f3df0f4f3d03f43fd
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 89539437
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30403dfc07c013c040c1000403c0cf0f3000c0c3033c0c01
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380c3f03800e3038f0e00c8cfd0ff7f3df0f4f3d03f4332
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 92739437
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc040c1f30403c0cf0f3000c0c3033c3c01
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc380c3303bc0e3c380320cc8cfdfcf40fd0ff400e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 111939437
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3c0f7c0fdfc30400c13c307303d3c007c03c00cf33030000c3c0300c3c3f001
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc30c0cc3fc00ff33e3c00cf0c3cccfbf03e0ccfb303e00cc8303e3c0f8f33e
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 118339437
noncomputable def c45tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c33c3cf000f0f3000c0c30f0c3f30
noncomputable def c45tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07cfcf0040fc0cf0f3cfcf0cfc
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c45tll c45tlr
noncomputable def c45trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3df304c3df0f7f3d
noncomputable def c45trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf8c3e3ff7ffd0ccbc3e
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c45t⟩
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tll.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tlr.values = true := by
  decide +kernel
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trl.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45trr.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 121539437
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc040c1f30403c0cf0f3000c0c3033c3c01
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e030cc3ef0f8f3ef3f43fdfcf40fd33f4332
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 124739437
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3c3fc3ff000f3f3033c3c3000c0c303cc3cf0
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x307cc1fff3c01fc07cfc0ff00fc3cf3f3c33f0ffc
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc83f20ff4ffdfff40fd33f4f3d30f7c3dfcf7cfd
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 92747437
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433c0304cf000c0c303cc003c
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0e3338c0e00c8332003830e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 124747437
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83320fc8c3e0ff4ffd03f4cfdf3f7ffd
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffbffe030fcfefcf80fe33f83fe
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 5187155437
noncomputable def c50tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f3003c033000c0c30f0c0f30
noncomputable def c50tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f003c0fc0ff0ffc303c
noncomputable def c50tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c50tlll c50tllr
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f73c1c3043c103f7ffc0ff0ffc33f0f3cfcf00fcf3f00c1
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3f30c0c30c0f303c30c0033ccbf320ccb3fd3ff7ffdcccb003
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50tlll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlll.values = true := by
  decide +kernel
theorem c50tllr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tllr.values = true := by
  decide +kernel
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c50tlll c50tllr (by decide +kernel) c50tlll_closed c50tllr_closed
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 11587155437
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f033c0304f3000c0c300cc0cf0
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f0cc8003030cc0f
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 67171437
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80c303f40c10f043fd00f03f03fc0f3000c0c3033c033c
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 67179437
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332030c0fd03043c10ff4ff000f0f3000c0c3033c033c
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 70387437
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8a80719b44566000d7126e700039b400100192a71ce700039b4acdc000e6d1ce9800058c9ba60001631d358000180000000006026b58000180acd6000163008a8003890
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc87403000116dd00e6e7006d74e456601b5cb9ce7006d74eacdc01b5d3800400716d500000190e09ce980036ad0000000c806b3580036ad9ba6000dab40000e2dba2
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088608988) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x711c5a01900018000), (unpackWindows 10 3 5 0x8aa2b39ba6e74eb374dce739d59ac0040000), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088608988) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 76787437
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x86b2000eaf008c800399085b400032700040064c9cb6b20000603355800058c00000000602ab58000180cd56000060359a800058c
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1001cdf9519a80037add66a000deb616d00037e5001039bf3d00000003201466a000d732b0d006fcf4cc3401bf3d335580037ad
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37715655356) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x23201be15b3580003b3e4660000ecfb5980003b3e000039bfa8919a806f82e00000190e0ab0b000060ecc2c000183b59a806f82e
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35980dfdd5bcc2c001f4cf3580dfdd5b466037f756c0004dfd403ac2c01bfbab30b006feea0000321d00eb0b0007d33
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2314048305238) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295123149698) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x398e6f00de01900018000), (unpackWindows 15 3 5 0x10b6b30d561a86b2046730b5616d66a8cd75982330cd619aac0040000), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37715655356) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2314048305238) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295123149698) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 86387437
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c10ff0ffcfff00fd
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffce030c3cefff43320fc8fce
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 89587437
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc043fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83fd3ff7ffd03f4cfd0cf4f3dfcf7cfd
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c3333bcce03c83f203383ce
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 92787437
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 102387437
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c10ff0ffcfff00fd
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fefff43320fc8ffe
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 105587437
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c10ff0ffcfff00fd
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fefff43320fc8ffe
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 118387437
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f40c10ff0ffcfff03c1
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fefff43320fc8ffe
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 121587437
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0f3c30f3c3c0cf3f3c
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f43c13ff3ffc03040fd
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fefff43320fc8ffe
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 124787437
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c10ff0ffcfff00fd
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fefff43320fc8ffe
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 5187195437
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f303c30f3ff00fc0ff000f0cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f43c1cf040c13ff3ffcc3043fc33f3cfc03f333c3cf3f3cc3f33fc
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0c3330c303fcc8003030f332fff4332cff4cfdf3f43fd3ff4f32
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3ffc3cf0cfc3003c0cf
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 7747195437
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7ffcf3f03fc3ff00c1
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c0c33ff7ffd0cc83c3
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 9027195437
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd030433d3cf4cfd
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0cc80c30f0cccf
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 11587195437
noncomputable def c67tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c67tll c67tlr
noncomputable def c67trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0cffdfff433233f7cfd03043c103f43fd
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tll.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trl.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 20547195437
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f40c10ff0ffcfff03c1
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc0c33ff7ffd0cc83c3
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 21827195437
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f40c10ff0ffcfff03c1
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc0c33ff7ffd0cc83c3
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 70243457
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c38fc133043c10cc8f010cf0c010fc00300cc00f000f00c1
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 73443457
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380c30cc8cc100c800e3c04c010c0433c00c003c00040c1
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 76651457
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c03c300cc800f200c3800c10c304033c000c0c030003f0300d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 76755457
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f430c13c304303d003f0c0fc000c3c03000cf000c1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0c0cc300f0c33c30cc3b330e003c8c0f200c38f003
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 79843457
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc300038030e0000c00c10c304033c000c0003c0c0040332
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 86243457
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e030ccc10cc800e3004f0100c003c0cf00c1
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 89443457
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e030c33233040320038c013c0433c00c003c00040c1
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 92643457
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380c300c83320038f01030433c00c003c3004cc1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 95843457
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e33043320c38c013c0403c00c03300cf00c1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 102251457
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf80cc30c03403cd00cc800fc0030430f0000c0c03000cf030c1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 102259457
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04001300430133c003c00c0c303cc033c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c33200f833e03343cd330400d0c34032
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 102315457
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c04ff000f033c03c0cf000c0c303cc03f0
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03e0cf830303343cd33043c13f04332
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 102347457
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f3c0f3000c0c30f0c3f30
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307f010307c010cf3f3c3004f01
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c82tll c82tlr
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccfef3f8f3ef0f833efcf803efff43320ff40fd33f7cfd3ff4c3e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
