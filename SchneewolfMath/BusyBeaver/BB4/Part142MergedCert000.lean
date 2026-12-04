import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c83M : Machine 4 := unpackMachine4 102387457
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0f3c30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f307f01f004f010304ffcfff3cfc03f0cfc0ff0c01
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc8ffdf3f43fdfff7f3d03f7c3dff04c3d3cf4cfd
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0cffef3f83fefffbf3e03f833e30fbc3e3cf8cfe
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 105443457
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030ccc10cc803e3004f0100c003c0cf00c1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 3948643457
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c0433c00c003cc0f333c
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc83323304c32f0cb332
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f8f3e03f833e00fb03e30fb33e
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc30ccc3033cccf
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 5228643457
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf0000c0cc30003c03320c3c800c1000c0033c0c304033e
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 7788643457
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13c040c1330433c00c033000f0c01
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 9068643457
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c13304fc1300430100c003c0cf0f01
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 10348643457
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304cc13f04c0100c003c0cf0f01
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c03e3cc8cf23fc833e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 11628643457
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f04f010304cc100f033c00c00f00fc0c01
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303030c0cf3fc803e0cc8f3233c833e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 16748643457
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf23ccbc320ccbf323304f01030433c00c003c3004c32
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff3fbf3e33f833e30fbc3e3cf80c3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 18028643457
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33e0ccf8f0f200cc830f2fc3c830c13c304033c000c3c03000307f0c1
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffff03f0c3fc0cc3fccfbf0033c0fcf0ff
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 20588643457
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c133043c10cf0c0100c03f000f0f01
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 21868643457
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc10f04c0100c003c0cf0f01
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 111843457
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c30c3cc30cc33e300f8033ecc00f30c10030430c100cf00030300c0c03ccc0040332
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 118243457
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc83c13f0403e0304c013c0403c00c00f00cf0cc1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 121443457
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030ccc10cc803e3004f0100c003c0cf00c1
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 124651457
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430c103cf000fc033f0c3f033fc0c0f0000c0c030333c0033c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc300f0c0cf200cf80f3e0cc343f0d0cf043fc10c0340332
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 124731457
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f4cc1f304fc13c07f01fff0c01f0040c1
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c99tll c99tlr
noncomputable def c99trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f833203c83f2f3f4ffd3cf7f3d33f7ffd
noncomputable def c99trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trl.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99trr.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 124739457
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c040fc00c003c0cf03fc
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7fc13307cc13f04c3d
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f80f23ff7ffd0cc83f2
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffbffe030fcfefcf80fe33f83fe
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 127843457
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030ccc10cc803e3004f0100c003c0cf00c1
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1353443477
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30730103040fc00c003c0cf3001
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cc0e0cc8f3233c8f0e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1385443477
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c003c0cf3c01
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cc3e0cc8f3233c8f3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 2627051477
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf00cc830f20330c000d00334033c000c0003c003043032
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 2627059477
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340c1003400100c003c0cf0301
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 2627075477
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8000d003340001000c0003c00cf000c1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c000f0033c00c300cc830f20000c0cc3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 2627091477
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf20c340c1003403c00c03300cf00cd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 2627099477
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340c1003400100c003c0cf0301
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2627107477
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf2033400d0c3433c00c003c0304032
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2627115477
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d03340c10f0400d0fc003c00c033003c033c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303030c0cf33c8ff230c83323cc8003
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2627131477
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30cfcc33c30f23c0c803320330c00fd00304c03dcc0f00030cc0c0303c00cf0c0fd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 2627171477
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03043c100f403c00c00f00fc033c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320ff4c320cc8cf2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 2627179477
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf40c100c003c0cf03c1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033ccf230c83323cc8ff2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 3929443477
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c100c800100c003c0cf0301
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c30e3cc8cf200380ce
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 3961443477
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c320cc80c100c003c0cf03c1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c0fe3fc803e0cf83fe
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 5187043477
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0cc30003c00cf00cc830f2000c0033c003040003
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 7747043477
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c0c130c803c00c03300cf0332
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 9027043477
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c80c100c833c00c003c0c04332
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 10307043477
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc833c00c003c0304f32
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 11587043477
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033cff23cc8cf20c0cc3203043c100f003003c03f00cf0332
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 14153443477
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304c32cc07cfcc0040c1fcf033c3cf0c3c00c003cf0f0cfc
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fffc3bcf2f03bf320cc8f3233c80c3
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 14159843477
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccbf33200307c0c100ccbf33c0c3f0033c000c300303ccf3f0fc
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcfcffff3fc03fff000c0cc3fc3c8f00efc0383cff
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 14185443477
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f304c32fc07cfcf0040c1fcf033c3cf0c3c00c003cf0f0cfc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc0c303ffcff3cf8c3ef0f8cf23ccbf32f3cbf3e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 14191843477
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3323c0cbf032fc30400c13c307303200cf0f03cfc0f3c03c000c3c030cc0f030fc
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3c3fff0ff0c3fc0cc3f03ff30ff3c30ff33efc00f333e3c0f8333e3ccfbf0c3
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 15427059477
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d303730dc307301030700dc00733c000703c00c003c0cf0301
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff0c3330f0ff33cb3323cc8c3200cb0320cc80c3
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 15427091477
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c33334c0d3c3433c00c003c0304c32
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 15427099477
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0d0c3400100c003c0cf00c1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0c303fcf3200c8c320cc8cf2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15427131477
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400c1fc0f7f03c000c3f0303c0f0033c
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf0fffc3fc30f2fc3f7f03200cc80cc3
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 15427179477
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f4f3d03f40c100c003c0cf03c1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc80c303fcf323ff4c320cc8cf2
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 15427195477
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c333f4c3d3cf433c00c003c0304c32
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 17993443477
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cbc0c13c307f0c100cf000c1000c3c030f00f0c0c1
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30e0cc3b330e3cc3bf3320cccb33323ccc830f2
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f3c0fc333fcccfc0cc3fc00cf0c3fc30f303f
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf3fcfcffff3ffccfff03fc30ff033fc3cff
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258879) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258879) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 18006243477
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c003073c3c3f0f3fc3c030f3cc3c000c3c030f00f03c3c
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3bf3320c3c8330e0cccb3332fc307303200cc8f332
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccff303f3c0fc333f3c30ff0c3fcc38f003fc00c0cc3
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cff3f3fffcff033ffccfffccffc0ff0c3fc3cff
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 18025443477
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf03f0c3fff0033ccfbf33e0330c30f2fc3040332003040030f00c0033c3c304333e
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 18038243477
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc307fcfc00304f0c1033f03cfc000c3c03000cf0fcfc
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0330cf03f0c3fff33e0c3c8333e3ccfbf003
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 20547043477
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c80c330c80c10f0403c00c03f00cf0332
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 21827043477
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff23cc8cf2030c3c130c833c00c003c0304332
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 20550243497
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x7d16c4015d42c00037085750e0000d3702175187e134d085d461f44b6c0000000031004000845b1171c0000187d16c8085d400000b0c0000000000c0142c8000003000002000c45c7085d461f84d2c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x21361f457d750d4d87e1870085c0003504c02177d16d4135d42d361f851d750b00000803000003107200c85d400370e2e0000000c41c08000045b107020085c34d87d4800006c41c803
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147145583024185) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1361f7d16c34d80034d87d145b1000c40000c0000), (unpackWindows 5 3 6 0x21721751750b000200000), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147145583024185) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 73443497
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c10030700c10c304033c000c0c030300f0c33c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f300330cc8030e30c3830c3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 7756643497
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0033cc0cf3003c000c0c030000f0c03c
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0cc830c1c03f000c1c030730c1
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30f30030c30cc30ec03c8030ec0c383003
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f03c330f0f3cc3c330cccc30f30c03c3
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 15436643497
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00130cf000fcc03f0033c000c0c030300f3033c
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cb033230cc8c032c030430c1cc3040332
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30f30030c30f030e0c03b300e00c38c30e
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff03c330f0f3cc3c330cccc30f30c03c3
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 20556643497
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cb033230ccb30c1c030430c100ccb00fc30cf000fc00cf00030300c0c03cc0cf000c1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303fc0f0cc3c3cf30cccc30f30c03c30330c30c3cc30cc30e00c3b030ecc00f0cc3
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 79843497
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc8c332cc30700c10c304033230cf0033cc0cf0003c000c0c030300f000c1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f0cc3cc30c0cc33330c00c3c030c3003c0c38c30ecc00c30c3
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 86251497
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2183e397b0086478e5ec022f1e3b7211790f8e5d445e51e397500043abcb9c00111e3aac1179000058c000000006024b4000018000100192e7008b8f8edc8
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x71d5e210011c76d9764bc46318f00000000c806f258003e2162f038c63c24bc0e318f092f0000e3c18bc00718f092f001c63c18bc46318f0
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1699733321968) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11790e3c72e021918f1cb80003abc38245e401f1cb80860e3c72e431718c7986f25c631e61bc9601c79850c58e31e61bc9638c79840000064382
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f25c63cc3b022fc7565cd0c58e3cc3bbc9638f30ed0c5c63cc3b022e000e44d0c5807cc3bbc96000100c0000c8740300015e1d00ef25807cc3b
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200785442606) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152528096865) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3abc8c7838f003e71d58c6238c4038c78e1f1c01900018000), (unpackWindows 7 3 5 0x45d179010cbc96862c0040000), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1699733321968) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200785442606) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152528096865) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 86259497
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x61b5000034e2142de0000d38821b5038902e1002184e271b5c000213890858086d44e240b840086d38908540000842189b1c0086c3890854086d400000b0c0000000000c0142c8000003000002000c46c7002180e271b5c
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x861b0034e2512186c34d38944838c0d389c410000224218884838c00389c4120e3134e2710542de4d34d388000000003100542de0d34d38850b7800d34e2186d40d34d38861b5134d34e21b50b0000e221
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 429720071361416) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x20e0e27173200839389c5cc886d40d38902e0000108621c0886d40038902e21b5134e240b8020e0e240c850083938903215b50b0d34e27900022242139b5b50b0034e2796d42d34d389e4000000310702
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x861b4d3894730086e2421522c861b003894736d42c34e2790db50b4d389e432186c34e251cc021b0000d41300022271760ec00000c41c8030086134e241b9b50b00000803000021887200db50b00389e43
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2302324281454) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147451817550417) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x108624d38834e20038a24214e270389c4d34c34d30034d38900e24000c40000c0000), (unpackWindows 8 3 6 0x2186c021b0086086d400839b50b000200000), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 429720071361416) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2302324281454) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147451817550417) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 86267497
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x47a1d75dbc96000fc840004195f2145e5e83175008b8fd0ec8022f9f43b20000000320192f401fb30000432beb9c0011e832ae1179000058c000000006024b4000018000100192e724bd7b3ecc0
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc979f434cc08bc19597b022e000e44c0000c8740300015f1d00ef258fd0d33021d9f419d91797b3e82e021c3f419d800032be382bc979f67da4000006438245e401fa0baf258000403
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239898357609) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf67ccaf803f67d91fb306573e80fd0f41801900018000), (unpackWindows 5 3 5 0x11745e5792c0040000), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239898357609) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 86291497
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f25c78edd0bc96edb3741745bb6cdd0bc96cdb374008bbb6cdc8022e3e3b721745b36cdd00000edb36800043364b9c0000cdb3681179000058c000000006024b4000018000100192e7008bb36cdc8
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3201a2f038c63c28bc46318f0a2f0000e3c24ba478e5eca2e91e397b28bc00718f092e83e397b24ba3b6c5eca2e8edb17b28ba336c5ec45e4cdb17b24ba336c5ec45e4edb17b28ba0f8e5ec
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599279263184) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1179007c72e00000190e0800033643825d1638c798400471db65d5d1601c7985745c631e61a2e9c76d8b517971db62d92e9c76d8b64ba6d9b62dbc96000f8851796d9b62da2e9b66d8b40046d9b65d
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1745c63cc3b5d1601f30ed7458e3cc3bbc97c76e8cef25ed9ba335d17b66e8cd745f1dba33022e000e44c0000c874030001b21d00e8ba463c72ea2e838f1cba4ba463c72ebc96000100c08bed9b913
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523845084974) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114930177) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x8c7838f003e71dbdb3718c471880718f1c3e39db6336c66c801900018000), (unpackWindows 8 3 5 0x22f45d24ba22f25d17792c0040000), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599279263184) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523845084974) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114930177) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 86299497
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45e43e397b1179478e5ec45e5c76eac008b8f8edc8022f1e3b7200043b64b9c0011b672e71179000058c000000006024b4000018000100192e70000578eda0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xedb388408bbb75e490000000c80400071db201bc96000f8864bc56318f092f1bac63c24bc0e318f092f0000e3c24bc00718f092f118c63c24bc3b758f0
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200803603948) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x45e518f1cb9179563c72e0001b670e09179007c72e45e438f1cbaf25eeb1e6100000190e0af25c631e61bc9601c7986f258e31e61bc9758c79840003b64382
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc97baf30ec08bbb6c973bc9638f30eef25c63cc3bbc9758f30ec08b8003913022fc76e44c0006c87403bc96000100c0000c874030000ce1d00ef25807cc3b
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1189857118) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1193129565) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x6ebcac7918f071e6d9c00f9c76ddbaeeb1ac6318c47188071af1d1e387c73b6c76c801900018000), (unpackWindows 5 3 5 0x11745e5792c0040000), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200803603948) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1189857118) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1193129565) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 86307497
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11c76d9740000003201bc96000f8868bc46318f0a2f001c63c28bc0e318f00010edb2ff117a478e5ec022f1e3b74117a0f8e5ec00100192e70000000018092d00000601179000058c022e3e3b7228bc00038f0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f45c63cc3bbd1601f30eef458e3cc3b022e000e44c0000c874030001b67d00c08bf1dba3345e918f1cb9179007c72e45e838f1cb80000064382bd1638c7986f45c631e610000edb3e8af258000403
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3248472137313) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x463c1c7801f38edc6311c6201c63c70f8e76d801900018000), (unpackWindows 7 3 5 0x45d17a22f2bd17792c0040000), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3248472137313) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 86331497
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45e51e397b1abc00038f045e43e397b008bc78edc8021a3e397b0086c78e5ec00111e3aad00043b64b9c00011e3b681179000058c000000006024b4000018000100192e7008b8f8edc8
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f258003e210011c76db74000000320192f118c63c115c46318f00001c76c8064bc0e318f0457038c63c115c00718f06af001c63c24bc00718f06af038c63c1abc46318f0
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2524367042800) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21b18f1cb9179463c72e021a38f1cb80003b6438245e401f1cb91790e3c72e022b18c79850d5c631e61bc9718c7986f258e31e61bc9601c79850d58e31e61022a38c79840000064382
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f25c63cc3b022b18f30ec08a8e3cc3b435638f30eef258e3cc3b435718f30ec08bf1db913435601f30ec0006c87403bc96000100c0000c87403022e000e44ef25807cc3b
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1147389782) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156823064161) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x463c1c7801f38edc6311c6201c63c70f8e76c801900018000), (unpackWindows 8 3 5 0x22e0455179010dbc9686ac0040000), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2524367042800) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1147389782) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156823064161) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 86339497
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2177a24e24dc086d40e240b842177834e24dc0021b4e2421502177800e24dc085de4d3893700002227185cf0000842111b1c000013890848086d400000b0c0000000000c0142c8000003000002000c46c70021b0e242150
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x83cd0d389c4120f3534e27105b50b0000e221000000003100400008908440120f3400e2710542de8934d38850b7838934e2142de0d34d38850b7800034e2142de0034d38850b7934d34e2142de4e24d388
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 148246402173828) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x21b5034e240b886d44d38902e0000108441c08020f4e240d850000000c41c0886d40038902e0085d389389e5b50b8934e2790085c389389e5b50b0d34e2790002224213db5b50b0034e2796d42d34d389e4020f0e240d85
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2170e271e630085d389c798db50b4d389e436d42c00e2790db50b0d389e436d42e24e2790c00008441c8030086c0003504db50b000008030083d389c60d800088938905e000003107200c021b89085413
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2263685208118) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144918793722945) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x224e24d38834e20038a24214e270389c4e24c38938934d34d30d34c00d34e24038904211000c40000c0000), (unpackWindows 7 3 6 0x21b0085c86d40083db50b000200000), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 148246402173828) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2263685208118) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144918793722945) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c151M : Machine 4 := unpackMachine4 86347497
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x86540e040b7c0086438107d4002194e041f5021771b4e06d0085dc0d381b402177134e06d0085dc81b81b4000022040c5cf0000841f1191c00001b8107c80865400000b0c0000000000c0142c8000003000002000c4647085dc00381b40
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6542c0003808400088107cf65000000003100542dc4e06d38050b71b81b4e0000008107c40150b7206d34e0142dc4d34d38050b71b4d34e0142dc0034d38021951b8102df142dc0000d38050b7034d34e0142dc0e06d380
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147696644262780) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x20f0e040c7e21951b4e040b8000881b8105e2195034e040b8000041f107022195000e040b886544d38102e0085db81b81c402170e06e0710085d381b81c5950b6d34e0716542c34d381c5950b4d34e0716542e06d381c4000000310702
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6542db4e0710d950b81b81c436542c34e0710c02176e041c336542c00e0710d950b4d381c430085c381070cc02190000d41300866041f504c00000c41c8030083db81031f9950b0000080300001f107200c02174e041c33
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2264756653182) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 445349457354865) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x206e06d38134e00d38000e08107db81b4e06c381b81b4db4d34d34c34d30034db8104e040381041f1000c40000c0000), (unpackWindows 6 3 6 0x864021721951950b000200000), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147696644262780) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2264756653182) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 445349457354865) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 89443497
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2223a328e40888e93a390000ca3288400000032018b96000e8840004e8ca21445d46526c0004519489c445c01d26c1117000058c00000000601cb400001800010019227111752749b0
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x88b28c75302233a31d4c08880037130000321d00c000328740302223a31d4c0045194646001149d1918000519438202233a4e8e40000064382445c01d18ba2e58000403
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36694473273) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4e9465003a4e9365263a4e746328c1d1801900018000), (unpackWindows 5 3 5 0x111445d172c0040000), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36694473273) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9052643497
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x115b46318e0456dd8c638115b00038e0456c01c638115b0e318e000100192a700046dd8a9c000000006024b4000018045640001631159619beb8
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8a8e31c59022b18c7164000336ec21022acdf712408a8071c590011dc32bb00000003201456ccdf63800040f0caec00111c32bb2b258003c21
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192775850208) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x476386560011bee195808a8f0cdca001038e1958004463865600011c33688000770cda2022bbec716400000643820001b760e09159007862e
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4619b757022acdba58c08ac638b33022bd8e2ccc08aefb8b33022a000e44c08a8078b330000321d00c0003b074030001866d00c08a8e38b33
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2965003830275) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37302246489) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x66fb866f7dc76388c7038e36ec0078df63d8c63188e3100e2cdbbb86470c1e1801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192775850208) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2965003830275) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37302246489) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 14172643497
noncomputable def c154tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4570000e3a115c463abb0457178eaec115c6afabb000100192a7115c007abb0000000006024b400001804564000163115c0e3abb0
noncomputable def c154tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115c6af18e87d7118c63a115c5e318e87d7178c63a1f5c0e318e8457001c63a1f5c00718e8457038c63a115c46318e8
noncomputable def c154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154999855336) c154tlll c154tllr
noncomputable def c154tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21f1d32bd00040f4caf4021e3d32bd0004474caf47d711d5e3a115c5f578e845703d5e3a1f5c0f578e845711d5e3a1f5c5f578e8
noncomputable def c154tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8ac631d6143ea01c758408a8e31d6143ea38c7586b258003d21021f7d32bd0004699eaf40000000c80408a8071d61
noncomputable def c154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173670644) c154tlrl c154tlrr
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155111979240) c154tll c154tlr
noncomputable def c154trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17d33a8808adf57d6100000190e08000474cea243ebabc758408a8f57d61022b78c75850fade31d61022babc758408ac757d61
noncomputable def c154trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x87de3a656001118e9958087c63a656001178e99580040e3a656456401e98b8004474cf3e022a3d33b280878e3a656
noncomputable def c154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110751394) c154trll c154trlr
noncomputable def c154trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10fa8e3ac33022a01eb0cd0fa807ac33022a38eb0cc00033dd403ac96000100c0000c874030001a67500c08a8003913
noncomputable def c154trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8adf4cc7b0011a675f5c08a8f4cc7b022b1d331ec08aeafac3343eb18eb0cc08ade3ac3343eb78eb0cd0faeafac33
noncomputable def c154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37251951667) c154trrl c154trrr
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1185916502) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166828313953) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xd33dabeaf1d463a1c7401eafabc7571eafabc6f18c6311c6201c6fa6474c1e9801900018000), (unpackWindows 7 3 5 0x87d408aa2b2021f592c0040000), c154t⟩
theorem c154tlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlll.values = true := by
  decide +kernel
theorem c154tllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllr.values = true := by
  decide +kernel
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154999855336) c154tlll c154tllr (by decide +kernel) c154tlll_closed c154tllr_closed
theorem c154tlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrl.values = true := by
  decide +kernel
theorem c154tlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrr.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173670644) c154tlrl c154tlrr (by decide +kernel) c154tlrl_closed c154tlrr_closed
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155111979240) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trll.values = true := by
  decide +kernel
theorem c154trlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlr.values = true := by
  decide +kernel
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110751394) c154trll c154trlr (by decide +kernel) c154trll_closed c154trlr_closed
theorem c154trrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrl.values = true := by
  decide +kernel
theorem c154trrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrr.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37251951667) c154trrl c154trrr (by decide +kernel) c154trrl_closed c154trrr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1185916502) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166828313953) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 20572643497
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b8dc806b258003c214564edf5ad11593b715dc0000000c80400446e4a9c0000edc6e81159000058c000000006024b4000018000100192a711593b7d6ac
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x461db8d7ac9b876fbdc08a8003913022bb8de44eb25e1dbec7ac96000100c0000c8740300011b90e09159007872e022a3c3b7280005c87403
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61db00f1b8dddb88f0e8dc801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 95843497
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc304c03c00cf00330000c0c03030cc0c33c
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330c0c030f00cc30e00cc8030ecc00f3c03
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 102259497
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf0c03c00cf3033ccc3c0003c000c0c0300c3c3003c
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cd0033700cd00f3730c10030700c10c304000d
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f033e30cf83003c0cc8c332000cb003200cc8033e
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3c030cc0c30c30c0cc3
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 102267497
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c03c0c0f3303c0c3c330f0000c0c030f00c0f0f0
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3403cdc0f34c3cd0c30730c130cf000c1c0304f0c1
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f8333ecccf800fe00cfb033e00ccb033230cc8c33e
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3cc00cf0030c30c0cc3
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 102299497
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0680037e0456001be7611583e6f9d84560fb3e7600040064a9c000000006020b40000180456000016300043ed8a9c
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59f6c210000000c806b058003c21000137db084086cdf67e0021b37cdf80086d9f37e0021a37d9f80086d9f67e0
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36119197664) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115800786ae022a37db10400000643820000fb60e0808acdf3c410010f9becd40043ecfb35022a37cf10408ad9f3c41
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22b67da18c08a8df6863022b37da18c0005b074030010fb61b5ab0580004030000321d00c08a8003813
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1139246806) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191853882165) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3ed8b3ed37d86fb59f39be637cdf67be6f00de01900018000), (unpackWindows 5 3 5 0x1154561582c0040000), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36119197664) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1139246806) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191853882165) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 102339497
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03dfc0f430c1fc00400c1cc30730f0300f3f030000c0c0300c3c0033c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330cc33efc0f8033ecc00cc3fd00ccbf0fdcc3f4f0fd00ff4f03e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 102347497
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03c3c3c3f0f0300f030f0000c0c030f00c330f0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7f0c100ff730c100cf000c10c304f0c1
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e30cf8333ecccf80332ccff4f3fdfcff4033e
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330ff0030c30ff0fe0c3fb30fe3c3fb3003
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 105443497
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330cc33e00cc8033ecc00c00c10c304c03c000c0c03000cf330c1
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 9068643497
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x320144e001bf3411383e8fcd044e0fcbf340004006499c000000006020b4000018044e000016300043e9699c
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113800766ae022797e6d0400000643820000fa58e080898df9b41000147d2c8400065f4b21022637d2d04089d1f9b41
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681536002849) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27058000403021a37e5f68086d1f97da021b97e5f68086d1f47da0010fcd9b3a70680037da021a37d1f68086e5f47da
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22797d216c0898df485b022747d216c0043e8fa3700014b1d00c089800381344e001be8dc0043f2fa37
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13136899) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1139369678) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x65f9a3f237e5f4b65f4a3e837d1f97be8f00de01900018000), (unpackWindows 5 3 5 0x11344e1382c0040000), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681536002849) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13136899) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1139369678) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 111843497
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc30c0cc3cc00c033e30cf830c3cc30400c10c304c03c000c0c03000cf00332
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 118259497
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x83988117ce6d60e3000e0711400088117ce6d6d42c00038085839800349b5c0000000031004838c00381c453986c38117d40000800311b1c0086c38117d4086d400000b0c0000000000c0142c80000030061b5000002c30839800349b5c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x39838349760cce61b0000d44b0086c0003504db50b00000803000003107200c020e0d25d83320e3000d25dc886d40038112e61b5000e044b8e31c0000d28100838381131f4e60e0e044c7d0000000c41c09838c00349772
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426166000799341) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x38000d20e04400c40000c0000), (unpackWindows 13 3 6 0xe61b0086d839820e6186d421b50e60e00839838c20e31b50b000200000), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426166000799341) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 121443497
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30430c1cc3040cc100cf0c33c000c0c030300f000c1
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f300300cc8033e30cf830c3
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 20604643497
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b8dc806b258003c214564fdf5ad11593f715dc0000000c80400446e4a9c0000fdc6e81159000058c000000006024b4000018000100192a711593f7d6ac
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x461fb8d7ac9b87efbdc08a8003913022bb8de44eb25e1fbec7ac96000100c0000c8740300011b90e0915900787ae022a3c3f7280005c87403
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61fb00f1b8ddfb88f0f8dc801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 127843497
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c304033c000c0c030300f0c33c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30c0cc30f30c30c300cf8c33ecc00f30c3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 131051217
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00d0c343320fc00c100c033003c03c1
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 134267217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3003c8000e0330c00cd000c000c100c340332
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 143867217
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c303030c30e03c800e000c0320c340cd030403000043010034332
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 166267217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00f2000f80cc300c3400cd000c03030003040332
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 7852667217
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2207a3e4d4004006491d0220000e4d40886f747c80000000060008800f47c802207dd1f200000003201
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x147db289109000058e0224000da4a125800038200107a3ed040046e8fb41001147da5940000064382
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36623153461) c173tll c173tlr
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1147b612d1096f7ba2f001001b612d10900fba2f0000fb6500d1090007a2f44247dee8bc0896e8f6da8497bdef7480891e8f6da849603ef7491091f745be4425bdd16fa1258007dd284967def7480000c87403
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170648024510) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b3ef603ee8fb6f743ee803d37479e8f000e01900018000), (unpackWindows 4 3 5 0x442404400040000), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36623153461) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170648024510) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 7855867217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80cdc33430d003700dcc370c1cc040c13cc00300cc3330c004cc1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f3c3033ccc3030f0c30f0cc030cfb33e03c8332ccc8f3200f8f03
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 131075217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c0320cc8003030400d00c00010c0430d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1411131237
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc003f00cfc030f0000c30030003c330f0
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30030cc0c33000c0ffc33ff000030c00c
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c176tlll c176tllr
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3043fcccff330fccccf300fcc33f30c3cc00f3303cc0c33000ccc0330c0cccc33033cc
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3ff4c3fd03ff403fdc3cf4cf3dc0ff4c33d00cf7033d03f04c0c100f0703c1c3f040f3d
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ccfc333c3cc3c330cccc3cf30ccf3203ccb0f320ccc80332c0cc8c332cccc80cc3
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2691131237
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30333c033200cf403fd0ccc830cc0030430f0000c3003030030c0c1
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 7811131237
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000fa648066a56d8fdd00226fa655126a50d8fdd044d4c7d159008bbe998900000c7d3281135000050c000000006026a50000180022e000e2400898003544
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x40d8fa4f0011b63e93c0000c87403022601b1ea8089bf6c7aa0001921d00c00453319dd00000190e0913531fb62900114c92e751350003629001001c67740005324382
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1074154397) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc7edf4cb1f4db1e363dfb6006ca64801900018000), (unpackWindows 4 3 5 0x22689a80040000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1074154397) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 10371131237
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c00cf0c33c03cf0c03c030f0000c30030003c330f0
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300333ff000033000c03fc30ff0c0fc033f0ccfc03ff0
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33300cc3033030ccc3c30cf0cc0c30c30c03c3000cc
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c3cc0cf3333cccf33003ccc3330cccc0f33303cc
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0403c1c0f04c3c10030700c133f303fcccff30c0c1
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4cf3d00ff703fd30cf40f3d33f04033dc0cf70f3d
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccb333203ccb0f32c0cc8c332c3ff4cffd00cc83332
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccfcf30c0ccfc333cccc3cfcc80cc3c330c3cc3
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11651131237
noncomputable def c180tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf000fc00cf0c33c03cf0c03c030f0000c30030003c330f0
noncomputable def c180tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30000cc0030c00cc3fc03ff00cfc333f003fc33ff0
noncomputable def c180tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c180tlll c180tllr
noncomputable def c180tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ccc3333030cccc3300ccc0033300cc03c330f0c33c30c0cc
noncomputable def c180tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff300fccc3f30cfcc30f3033cccf33003ccc0f3333cc
noncomputable def c180tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c180tlrl c180tlrr
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c180tll c180tlr
noncomputable def c180trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc133f0703c130f040fc1c3304ccc1c0304c0c10330403c1
noncomputable def c180trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffd33ff703fd30ff40ffdc3cf4cf3dc0cf4c33d03cf403fd
noncomputable def c180trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c180trll c180trlr
noncomputable def c180trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0c0ccf320fccb3f32cccc80f32c0cc8c3320cccb0f32
noncomputable def c180trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333f3cc30333f0ccfc330cccc30cc0f33030330c3cc3
noncomputable def c180trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c180trrl c180trrr
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c180t⟩
theorem c180tlll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlll.values = true := by
  decide +kernel
theorem c180tllr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tllr.values = true := by
  decide +kernel
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c180tlll c180tllr (by decide +kernel) c180tlll_closed c180tllr_closed
theorem c180tlrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlrl.values = true := by
  decide +kernel
theorem c180tlrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlrr.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c180tlrl c180tlrr (by decide +kernel) c180tlrl_closed c180tlrr_closed
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trll.values = true := by
  decide +kernel
theorem c180trlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trlr.values = true := by
  decide +kernel
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c180trll c180trlr (by decide +kernel) c180trll_closed c180trlr_closed
theorem c180trrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrl.values = true := by
  decide +kernel
theorem c180trrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrr.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c180trrl c180trrr (by decide +kernel) c180trrl_closed c180trrr_closed
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 15491131237
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333df0304033d00304f0ccfc330c0c1f0033f0f03003030f0000c300303c3c030cc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fff3320330c3cff0cccbf3fd00cc833fdfccf403fd3cff4f332
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20611131237
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x88cc00336484c90003364870c00033648105cf9128340000e9f2220105c00328342e50e9f3044103c0031a106c88000140c7a88000140c4428000060000000000600282800006002e50000140c103cf911a10
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xf9108015d0d4ad6b10000000308015d0419b56e85d254ad7cd4410419b56e8410d4ad6b1092f892970b4410c19b6cac5d0c19b6cac286091d4c7c88f4003446c309819248747ce019260a441254ad7cd4
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9266392155244) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x2880dba831d28816b5930d92b96b5930d2880dab87057ce019b74c1871019b7acd92b8dab8705309819b7491002018d2e3d002088d2e3d6c88003242900208841e1d2e5000324297a880032429871019266a5
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x5d25d475cfb87109295af74125d475cfb410c92988db002091d3e5f2e51d4740635d0c92988db92f8dba8ee288f4192528a2860dba8e9a105c1923a5200001840e0200008840e0286d8192528a00002071003
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10082666054429) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8615370269) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x36e94ad24a4e9f247419b0648f912210184000c000), (unpackWindows 19 2 7 0x174941261c45d0d04392fa23d7ce21b692b8c267a89b222880a18105cb940020000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9266392155244) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10082666054429) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8615370269) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23171131237
noncomputable def c183tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc33cf0c33c03cf000fc030f0cc3c000f0000c30030c03c00cf0
noncomputable def c183tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c330f0c00c33030c30c30000cc00303ff003fc30ff0cffc0c00c
noncomputable def c183tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c183tlll c183tllr
noncomputable def c183tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc333303ccccf33330cc03330c0cc0033300cc0c3330ccc
noncomputable def c183tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0703c10030700c130304cfcc0ff300fcc0cf3333ccc3f333fcc
noncomputable def c183tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c183tlrl c183tlrr
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c183tll c183tlr
noncomputable def c183trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c3fdc3cf4cf3d00ff7033d30cf4cfc103f070fc100cf40f3d
noncomputable def c183trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccb3f3203ccb0f3233cc8c3320ccc80332c3ff4cffdc0ccb3332
noncomputable def c183trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c183trll c183trlr
noncomputable def c183trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc330cccc30ffcb3ff20330c0ff2c3fc833f2c0fc8c3f2ccfc8cff2
noncomputable def c183trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc33fcccff03ffc3fc3cff0f0fc3cf30c0fc333f0c0cff
noncomputable def c183trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c183trrl c183trrr
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c183t⟩
theorem c183tlll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlll.values = true := by
  decide +kernel
theorem c183tllr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tllr.values = true := by
  decide +kernel
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c183tlll c183tllr (by decide +kernel) c183tlll_closed c183tllr_closed
theorem c183tlrl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlrl.values = true := by
  decide +kernel
theorem c183tlrr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlrr.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c183tlrl c183tlrr (by decide +kernel) c183tlrl_closed c183tlrr_closed
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trll.values = true := by
  decide +kernel
theorem c183trlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trlr.values = true := by
  decide +kernel
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c183trll c183trlr (by decide +kernel) c183trll_closed c183trlr_closed
theorem c183trrl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trrl.values = true := by
  decide +kernel
theorem c183trrr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trrr.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c183trrl c183trrr (by decide +kernel) c183trrl_closed c183trrr_closed
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 7811131257
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c03330000c3303000cc33330
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c1cf330c0010030730cc0cc33330c0c3303ccc
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd033f4ccfd00ff4c33d33304c03d00cf4c0fd
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333f3332cc0c803320ccc80cc3
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c185M : Machine 4 := unpackMachine4 10371131257
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433dc307301030403d3330c0c3c30f3000c0c3033c3001
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33cc80c3330cc320cc83fd03f70fdcff7332
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 20611131257
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3073fcc3000733cccc33033cc0ff33300cccfc03ff000fc00030cc0c030f00cfc030cc
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0330c00ff00cc83032cc0c80f3203ff403fd30ff40f3d300f4033d303f4cffd
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23171131257
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf73c1cc040c1c30403d
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23cc83f2cfc83320ff73fd30cb332
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c30ccc30f0cfc3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 137531277
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f7000100307300c000c330300c3c030cc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c30c3cc30c0332303f403fd300c8c00e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 143931277
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x7300c0c33330cc0c3c330f0000c03030cc0c0300c
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c33d003f700fd300f4033dc0304003dc00f7033d
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000f033230cc8c00ec00c8c032c0ff4c3fd000c80332
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3c030cc0c30c30c0cc3
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 150331277
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03dcc03030cc0030430f0000c03030cc0c0300c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33003830c3cc30cc032003f4c0fd00ff40332
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 153531277
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f7300100004300100304300ccc0333030000c030300c3c030cc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30c0cc33003800c30c30cc03200cc803fd003f4c0fd000c8000e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 182331277
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300ff40332300f800c1000c030f00c330033d
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 185531277
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c033e30cf8033200cf403fd300f80cc10030430c10c33000300c3c03cf00f3303cc1
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1411131297
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c0330c0c3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dcf0403dc0f40c1c3040010f30fcc0c043c1
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f3033cc8003c00f0320ccb3fdc3f43fd00cb332
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3c3c30ccc3cf0c30f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 3971131297
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0c033300c0c33030f0000c03030cc0c330f0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdc0cf4c33d003f4c03d0030700c1c00f4033d
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00300ccb033230ccb003200ff703fd30ff4c032
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c3cc3cf30f0cc30c30f30c30330cccc3
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 7811131297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f430ccc000400c10c3c0300c000c03030cc0c3300c
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c30c3cc30c0cc3300c80332003f4c0fd00ff4c003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 10371131297
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4f0c3330cf000c0c303cc0c0c
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f703d03070c100f433d
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c197tll c197tlr
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f30f033ccc3030f0c3c03f003ccc8f3230cb3fd00cb0320ccb303
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 20611131297
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00ff403320330c00c1000c030f00c330033d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 23171131297
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0f433dc3043c100f733d
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030f3f23fcb0033cc8cf2c0c8332ccc83f2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0f03f330c3c3cf0f33f
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 134331457
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c03f003c30f033c33303cc0c3000c3030f0c3f30
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf004cfcf3f0ffcf0f0f3c3fc3ff030f3f3c
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f403df0f433d0f04fc10304cc1f307fc1
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e030fc0e0c38f0efff4332f3f43fd3ff4c0e
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 143931457
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0007f03c0c3f030f0000c33030fc0c3303c
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f4033d303f7c03dfc00400c1300f4f03d
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c201tll c201tlr
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330cf0c3fc30c30c33000fc003cc30cf00e0c03b300ef00cbf0fd00ff4c03200ccbf00e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 150331457
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c33c3cf000f0f3000c0c30f0c3f30
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c013c07cfc3cf3f3c33f0c01
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f433df30403df0f7f3d
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc38c0efff4332003bc0e
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 153531457
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfc3cf3f3c33f3c01
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c203tll c203tlr
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0efc38c0efff4332f0383fd33f7cfdfcf4c3df0f433d03f4ffd
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 156731457
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfc3cf3f3c33f3c01
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fdf0f433dfcf4cfd
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc38c0e00c8332003bc0e
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 182331457
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c33c3cf030f0f3000c0c30f0c3f30
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfcfcf00fc33f3c01
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3d30f7c3d0cf7f3d
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf8c3e3ff7ffd0ccbc3e
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 185531457
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc04cfc3cf3f3cf3f0c3c33c3cf03cc003030c3c30fcc3c3c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcf8c3efff4332f0f83fd33f7cfdfcf403df0f433d03f4ffd
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 188731457
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc100f7f010307cc13ff3ffcfcf0cfcf3f3c01
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8ffdfff433233f7cfd0cf7f3d03f43fd
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 169531477
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c03fd00cc8f03efc00400c1000c030f00c3f0033d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 182331477
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300ff403323c0f800c1000c030f00c3f0033d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 188731477
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc8033d00ff40ffd0cff03ffc000c030f00c3f000c1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c3ffe3fff80cc30cff8f3fe0c3f8f0fe00ff80ffe
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 7811131497
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1300f4c33c0c3f3c0010c0f3303c000c330300c3c0033c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f30c30330cf00f00cc8f003303f403fd3c0c830c3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 9091131497
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcfc3c0f03cfc0f030f0000c0f030fc0c0f0f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf7f03d00cf4303dfc3f3c00100304f03d
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320cff4f3fdfcff7f0fdfccf430fd3c3f403fd
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf00f00ccbf0030330ff00f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 20611131497
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f00ff403320330c00c1000c030f00c3f0033d
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21891131497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f4033df000400c10c3f430fc3c3f0f03c000c030f0fc0f3f0fc
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0330cf03f0c3fff03200ccbf3fd0cff4f3fd3c0cbf003
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 134339217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c3833d3f0403d0cc8cc13c040c10fc00300cc00f030043c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 137539217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380c30cc833d00c800e3304f010304c0100c00010c0403d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 143939217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0c00e00c83320c3803d0304cc10c040300004c013c0433d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 150339217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e030c33d0cc800e0304cc100c0c013c0403d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 153539217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e030c3320cf403200380c13304c0100c00013c0403d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 156739217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380c300c83320038cc100f4f0100c0c01030433d
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 159939217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380030cc833d00c800e3304f010304c0100c00010c0403d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 7852739217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3304fc100f4f0100c033030040c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 20652739217
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43c13f0403d3c040c100c03f03004cc1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7855939217
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3040cc1cc30400c10c304f0c130004f330fccc03330000c00330cccc33001
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd3ccf4333dcccf7f33d30cf7c03d00cf7fcc1cf304fcc1300f7c33d
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfb333e30cfbc03e00cfbc33e00cc83032cc0c8fcfd0f3f73cfdff3f4c03e
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cfff30f3cc33f30c00cf0330cf0c3fc30c30c3fccfb3003cc30c3cc3
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 182339217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc803d0cf403e0f040c13304c0100c00f03c04fc1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 185539217
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030c33d0cc803e0304cc100c0c013c0403d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 188739217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f304f0100c0c01f007f01
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f433d00f4c3df0f4f3d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f80f23ff7ffd0cc83f2
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffbffe030fcfefcf80fe33f83fe
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 191939217
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030c33d0cc803e0304cc100c0c013c0403d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1411147237
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040cc0f300c10fc000c00c033003c030c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320cf4c320cc8cf2
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1411147257
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf430103040cc00c000c0c30001
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1411147297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c3c80cc30003c033d000c000cc003040332
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1411147337
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf200f40cc030400c00c03300c3033d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1411147357
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf430103040cc00c000c0c30001
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1411147377
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf20cf40c100f430c00c000c0330032
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1411147397
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0c040c100f40cc00c000c0c30001
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c0c3033ccf230c83323cc8003
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1411147537
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc030403c00c00f00fc033c
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320cf4c320cc8cf2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1411147557
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f040fc00c003c0cf03fc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033ccf230c83323cc8ff2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2726347217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff03e0330c303e00cc830f23c0f8f0fd003f430fd0030400303c0c3f03000cf7f0fd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3990347217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf0c38cf200380ce0cc833d30c80c100c033000f4f32
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 4022347217
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f433d30c80c100c00f00fc03c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff80c3033c33e33c8ff200f80fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 5251147217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320cf403230c80c100c00010c0403d
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c0c333c80030c0c00f
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 7811147217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c33d30c80c100c033000f4332
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 9091147217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c833d00c80c100c030100f4332
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10371147217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc803d00c00c10cf4f32
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 11651147217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c0ccf23fc80c30cc833d30c83c100c00c100f4f32
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 14211147257
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc30403dc0f7001cc04f0c00c0c0c33300c1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccc303ff0ff33c80c30ccb3323ccb0c3
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 14211147337
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0c303fcf3230c833233c803d33300c10c300300030c0c3c3033d
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 14211147357
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c30cf40c100f4f0c00c0c0c3330c32
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14211147537
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c13cf00fc00c03f030f0cfc
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc80c303fcf320cf4c320cc8cf2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14211147597
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c30cf40c100f4f3c00c0c3c33f0c32
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 15526347217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc300ffcf03e00cc830f2fc0f830fd3c3f400c1000c3f03000cf7f0fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 18051147217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fcc833230cbc32ccc833d00f703d0304030c007301c30733d
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fff3fc3ffc3fff3f03fccfff0ffcc330ff0c3fc0c0c3330cf3f
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 20611147217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c80c330c803d0cf40c100c03f00f04332
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 21891147217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff23cc8cf2030c33d30c83c100c00c100f4332
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1411155237
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303200cc8c33d00cf7033d0c0c800c1c0307000c000c0000c30004c03d
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c330ccb3003cc30cccc3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1411155257
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf403d03070c1c0f70010c0430c00c000c0007301
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3330cf32300c332c0c8c32ccc8f03
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1411155277
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320c0cb303230cf4033dc0cf40032000f400c1c0307000c000c0000c30004c03d
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf0033f00cf0f30f0cc33330f3cc3cc30f00c30c30f300330cc830030030c0cc3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1411155297
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4032c0f70c100f433dcc070010c0430c00c000c00040c1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33c0c0c3330c003300f33230c83323cc8303
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1411155357
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc30403dc0f7001cc0430c00c000c00040c1
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3330cf32300c332c0c8c32ccc8f03
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1411155377
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf403200f703d0cf7301030430c00c000cc0070c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0c3c30ccc33cc8c0330c8332ccc8f03
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1411155397
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4032c0f70c100f433dcc070010c0430c00c000c00040c1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33c0c0c3330c003c00f33230c83323cc8c03
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1411155477
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303200cc8c33d00cf7033d0c0c800c1c0307003c000c0003c30004c03d
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c330ccb3003cc30cccc3
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1411155497
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1411155557
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1411155597
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 3974355217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccb303230cf4303200cc8c03d00cf400c1000c0c001c0307033d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c3c003b3003cc30cccc3
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 3990355217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb0fdc0cb33dc0f433d03f4cc103070c1c004030c0c0c30cc0403d
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cf0f033cfc3c30ccc3303cf03cc38c03003b3323ccb0f20c380c3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 4006355217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcc040c1c304cf000c0c303cc3001
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb3fdc0cb0fd0cf733d03f43fd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030cfb33e300c03eccc8f32c3cb03e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33cc0fc30ccc33f0cf0f
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 4022355217
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0730103070c133c0ff000c00f0c3c3001
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fdc0c8c32ccf70fd00f703d0cf43fd
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f33ec3fb3fe00fb03e3ccb0f2cfc833e
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cfc33cccf3f0cc0f030f0c3330cf0f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 7811155237
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f4c33d033f4c03d03304ccc100cf4c00103030cc0c0ccc0003000cc30330cccc000c1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333f330fcf30c330f0033c0cc30c30f30c3ccccb303200cc83332cc00c3cc3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 7811155257
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0400c1330040301c0c040c0c330303330000c00330cccc0c001
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb303230cf40cfd333f40c3d330f4003d03304ccc1300f4033d
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f3303cc00c3c03cf00c3332ccccb3c32330c83c3200cc83003
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 7811155277
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8194000001004839911d59b8038e6447566e0102c80000040100839d58c4950838e756312540000000000c00021911d59b4000021d58c4950e38e75631254
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38e38475665f4e6600001197500838475665f4838e11d5997d00839d59b5594838e7566d5652194000002c3400080031191d00021d59b5594e38e7566d565
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21940011d58bc00000c41c803660640000404c02190000d01338e4847567cc9981900011d426502c00047488021211d59f3220e4847567cc9940b00000803
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xe39511d58c6f39980011d599c021511d58c6f20e54475631bc83990047605b00839d59f392c838e7567ce4b38e39d59f392ce3990047605b
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 36329475659) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x47447560031000040000c0000), (unpackWindows 12 3 6 0x39981981938e64839900864865038e38838e00839940b000200000), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 36329475659) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 7811155297
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x31004865000000b0d38e39d58c495102c800000401419400000100400087563125400839d58c4950839911d59b400000000000c00021911d59b4038e6447566d00838e75631254
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe38e11d799750000000c41c08e6500001197500838475e65d4838e11d7997500839d59b5594838e7566d56521280011d7964e4a000475e5900021d59b5594e38e7566d565
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 34362956061) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x848475680cc839211d5a033008640003404c86500047562f39940011d58bd940b00000803000003107200c839211d79d826506400047508021211d79d8238e48475e7609941900001013
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x83990047507b38e64011d41ec021511d58c6f20e54475631bce39511d58c6f38e39d79d392c86500047566700021d79d392c020e75e74e4b20e39d79d392ce65000475667
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250216503943219) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 444249942334754) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x475e0047447560031000040000c0000), (unpackWindows 15 3 6 0x1941938e64839900864e39220e48021239940865038e38838e00839940b000200000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 34362956061) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250216503943219) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 444249942334754) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 7811155337
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30004cc01300300c0c330303330cccc33030000c0303000cc0000c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f4ccfd30cf400fd303f4c03d330f40cc100304c0c133304033d
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30c0cc3cf00f33030c30c3332ccccb3c32cc0c83c3200ccb3003
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f03f3c0fcf30c300fcc03c330f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 7811155377
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc130304c00133004c301cccc00c0c000c003300ccc0cc0c
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c8c33d033f4ccfd030f4cc3d33304003d300f4033d
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ccc0f30030f00f3c030cccb33320f0cb3c3200cc83003
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 7811155397
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0400c1300040c01330040c0c330303330000c00330cccc00001
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303230cf40cfd333f40c3d330f4003d03304ccc1300f4033d
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f3303cc00c3c03cf00f33320000c03320f0cb3c320ccc83003
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 7811155437
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d033f4c03d003040cc100cf40c3c330f03330000c00330cccc0c001
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3033c330f0f30f3cc3ccc3c30c3cc30c03320c0cb3032cc00c0cc3
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 7811155477
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3032033f4ccfd00cf40cc1300f4c33d300040c3c330f03330000c00330cccc000c1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfccc3f3cc30cc3c00cf0330c30c3cc30f333200cc83332cc00c3cc3
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 7811155497
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304cc3c300073330000c003300ccc00c3c
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80cfd333f4033d03304ccc1300f4c33d
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30f33030c30f300300cc83332cccc83303
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330f0f30f3cc30cc3c00cf
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 7811155537
noncomputable def c280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c030f0cc3c33330000c003300ccc000f0
noncomputable def c280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33004c33c30004cc3ccf3c0c03c030f0033c
noncomputable def c280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c280tlll c280tllr
noncomputable def c280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f403c130f040cc133c0400c130304ccc1
noncomputable def c280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff40cfd333f4cf3d00cf4c33d03cf4c0fd
noncomputable def c280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c280tlrl c280tlrr
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c280tll c280tlr
noncomputable def c280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc83332ccccb3c320c0cb30320f0c80332
noncomputable def c280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c30c3cc30f3303cfccb3003cf00f3f03
noncomputable def c280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c280trll c280trlr
noncomputable def c280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330fccc3f300fcf30c33c3ccf0f3c0f
noncomputable def c280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33ccccf0f33f30cf0033cc0cf0c33c0ccf
noncomputable def c280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c280trrl c280trrr
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280tlll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlll.values = true := by
  decide +kernel
theorem c280tllr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tllr.values = true := by
  decide +kernel
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c280tlll c280tllr (by decide +kernel) c280tlll_closed c280tllr_closed
theorem c280tlrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrl.values = true := by
  decide +kernel
theorem c280tlrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrr.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c280tlrl c280tlrr (by decide +kernel) c280tlrl_closed c280tlrr_closed
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trll.values = true := by
  decide +kernel
theorem c280trlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trlr.values = true := by
  decide +kernel
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c280trll c280trlr (by decide +kernel) c280trll_closed c280trlr_closed
theorem c280trrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrl.values = true := by
  decide +kernel
theorem c280trrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrr.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c280trrl c280trrr (by decide +kernel) c280trrl_closed c280trrr_closed
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c281M : Machine 4 := unpackMachine4 7811155557
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x31070240f89f81f816400087d66d56521941f58c3d3400083137191d000016313708503e20047e0592194000002c3502c8000004010000000031004021981f59b400000000000c00021911f59b4000021f58c4d5000080031191d
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85607d631bc021958c4d07321941f81f58fd940f11f5a2336503e07d688cc021511f58c6f008640003404c00000c41c803000013707200d940f81f81f8a6502c00047c89940f11f81f8a6502c0000200c86500047d62f
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 825689858) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x207e011f81f81f0047cc4dc81f5847d658c4df58c0031000040000c0000), (unpackWindows 6 3 6 0x86486506503d940b000200000), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 825689858) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 7811155577
noncomputable def c282tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f30cfcc33330000c003300ccc00f30
noncomputable def c282tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30304cf0100304cc01030f0cc3c30004c301
noncomputable def c282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c282tlll c282tllr
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0cb30320f0c8ccfd303f40cfd0c0c8cf3d30cf40f3d330f4ccc130f04c03d00cf400fd
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3ccc0f3f03cc30f30030c3cb30f2cfcc83332cccc83f32003cb3c03
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3ccccf00f3cc0cfcfc3c00cf0333f330fcf03c330fcc03c33c3ccf0c300f0f03c3f0f
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282tlll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlll.values = true := by
  decide +kernel
theorem c282tllr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tllr.values = true := by
  decide +kernel
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c282tlll c282tllr (by decide +kernel) c282tlll_closed c282tllr_closed
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 7811155597
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc130304c00133004c301cccc00c3c000c003300ccc0cc3c
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c8c33d033f4ccfd030f4cc3d33304003d300f4033d
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333030030c3c03cf00c3303cccc83003cf0c803320cccb3003
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccfcf30c330fcc30c0cc30f30f330f
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 9110355217
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c303030c0301
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f433d330403dc0f733d
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b00e0c38f3230c8332ccc800e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cf0f033ccc33c0c0c3c30cc0f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 9142355217
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c133c300100c00f0c3c0301
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd0ff73fdc0f433dcf04fc100f733d
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c33eccf8c033cc803e30c8332cccb03e
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033f0cf333cc0fc30ccc33f0cf0f
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 10371155217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d0cf733d03070c100c3001cc0403d
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc30ccc3033cf03ccc8f32300c0c3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14211155277
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33010304f0cfc33001f3c0c0c00c3c30fcc3c0c
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcfd3ff7ffdccf70fd00f703d0cf4cfd
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc033c0c0c33ccbf32f0c8332cccb0f2
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0fcf3f3f0ffc330fff3f
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 14211155337
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd00cf400fd00307300c30004c03d30033f030000333030000c030303c0c0300c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fffc0fc00ffcc0fc0cc30c0fcf03fcc00f303200ccbf0fdcc3f4f0fd0c0c830c3
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 14211155477
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c800c1300f4033d3c0f3f03c000c0303ccc0f0c001
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcc0ff0c3ff30ff0c30c0cc3fc0c80332cc00c00ff
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 14211155537
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fc003f0c0fccc0f33ff00c0f0f03c03fc033f0ccfc3f030000c0f03000fc03ff0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc13fff03ffccfff0c00103ff333fc3cff0c3fc3c3f003fc0cff0cffc
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc80f320c0c80ffd33ff73032fc3f730fd3c3f4c0fd00cf40f3d0c3f4c3fd
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffcc0ffcc3ff33fffc0ff303f3c0fc33c30c30c0cc30ff0c00ff
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 15491155217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32ccf7c3d0cf4f3dc0f70c100f730100c30010304c3d
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfff30f0c3330c0fffc0fc033c0ff32ccc8f32300c0c3
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 16806355217
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c8f0fd0c3f730fdfc3f400c1300f7f030000c0f03030004033d
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc00ff3c0fff03f303ff30030c30f303e00cc8303efc0f80cc3
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 20611155237
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1261295d3586c61284495d8d60000895d3586c2184a574d61b18498125766340000000000c02699e0000151000860495d98d0022112576358
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49848054e851400080031211d21848054e851400000000c40149898012599d189a600011e9458b2000001004885600000b0d
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147497771689588) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2158b000008038562c0004948886260153919a49898054e4669261295d8db8562698001539e4000895d8db852184a57636e14000000310702
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6126153914a6d849b12574d8f0086153914a6d84a10005563b008840003584c885600495d2f4a158012574bc021b12574d8f
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 205637635) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325824809012053) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x494495d00054054e0031000040000c0000), (unpackWindows 14 3 6 0x6269926262189984a10088584980086128562215926122184a158b000200000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147497771689588) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 205637635) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325824809012053) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 20611155257
noncomputable def c294tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x5a75160048db3d6002165801236cf5800021d0048db854087545801236cf5891d5160048db3d60021d50f423a562c0247543d08e958b0091d500123a562c0000000000000c00000000f4236e1205969d40048e958b165a750f423a562c
noncomputable def c294tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x91d5166cf41f5a7169d459b3d07d69c5a751600011f5a7002165800047d69c21d5166cf41f5a70000000f4236e19021d51600011f5a70021658f4236cf5891d5163d08db3d6169d458f4236cf580000081236cd599247545800047d69c
noncomputable def c294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609469806172098392) c294tlll c294tllr
noncomputable def c294tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x247543d08db2cf565a750f4236cb3d0002160048db9cd4091d5001236cb3d5969d40048db2cf4021d50000000b0d0000080000c4747400000000000c4017542c8000000100565a7500000004010000004236e1100400002236e111d1d
noncomputable def c294tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9d45960000049df485965800001277d0002164236cf416400002048db859757545960000049df4021d5108db3d0590247544236cf416565a75048db3d0590087541236cf4164091d5048db3d0590002161236cf416565a75108db3d059
noncomputable def c294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10047756442957) c294tlrl c294tlrr
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 146785108121244) c294tll c294tlr
noncomputable def c294trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x21d50b0000048c8945969c0000123525a75166cf4239e940000000003107020000008db8441c0802165800048e7a521d5166cf4239e9647545800048e7a59d45968db3d09df4021d50f4236cb855a75160001239e96475459b3d08e7a5
noncomputable def c294trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x21d000003504c00087508db854130000006e1107200d45969c0000014135965a7000000504c00002236cf4135a21d50b000000200d45969e36cf4235200021d8db3d08d4800247636cf423525965a78db3d08d4800000000c41c803
noncomputable def c294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1610434615116374866) c294trll c294trlr
noncomputable def c294trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x5a750b6cf423a5bc000021b3d08db770085a7000123a5bc87542db3d08e96f91d50b6cf423a5bd45969d08db3d44391d50b000123a5bd45969c48db3d4430087540001236cbc00247448db3d44300091d4236cf510d69d42c00048e96f
noncomputable def c294trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9d45966cf4236e7c859659b3d08db9f9d45960001236e7c85965800048db9f7545966cf4236e7dd5169e36cf41f8f9d45a78db3d07e3e75169c000011f8f0002190048db361dd5169c000011f8f2165a70000047e3dd5165800048db9f
noncomputable def c294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10012592757623) c294trrl c294trrr
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 116987847715) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2112581452795488125) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x6cf4230001234236e13d08db0048db8db3d04236cf1236cf8db8440000c4000004000003000000), (unpackWindows 19 4 6 0x5965a75165a700002400091d00021d2165969d45967545960085965a751691d51621d5160002165969d402475400875421d50b000008000000), c294t⟩
theorem c294tlll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlll.values = true := by
  decide +kernel
theorem c294tllr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tllr.values = true := by
  decide +kernel
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609469806172098392) c294tlll c294tllr (by decide +kernel) c294tlll_closed c294tllr_closed
theorem c294tlrl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlrl.values = true := by
  decide +kernel
theorem c294tlrr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlrr.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10047756442957) c294tlrl c294tlrr (by decide +kernel) c294tlrl_closed c294tlrr_closed
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 146785108121244) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trll_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trll.values = true := by
  decide +kernel
theorem c294trlr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trlr.values = true := by
  decide +kernel
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610434615116374866) c294trll c294trlr (by decide +kernel) c294trll_closed c294trlr_closed
theorem c294trrl_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trrl.values = true := by
  decide +kernel
theorem c294trrr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trrr.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10012592757623) c294trrl c294trrr (by decide +kernel) c294trrl_closed c294trrr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 3) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 116987847715) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 3) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2112581452795488125) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 20611155337
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33330c3cc3033033f0ccfc00ccccfcc00f300fcc03330000c00330cccc003f0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f4c3fd303f40f3d33cf40cfd00cf40fc1300f400c133f30c00103304c33d
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0c3fc3cf30c0cc30f30c33c30c30c0f32cc00f303233ff4303200ccb30c3
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffcfffc33ffcc3ff3cffccfff3f3f003ff333fcc0fc333f0fcfcc0ff
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 20611155377
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1300f4c00103f30cfcc00304c0cc3333033f0000c003f0ccfc0c3cc
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8333233ff43032cc0c8ccfd30ff4cf3d30cf40f3d303f40ffd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0c33c30f30f3cc3ccf0c30c3cc30f3f3203cc83f32cc00c0cc3
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcf3fc33ffccfff30ff033fc00ffcccff3f3f303fcccff
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 20611155397
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c13330403c100304cfcc30004c0c130f30c0cc3333033f0000c003f0ccfc00fcc
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3332cc0c8033233ff4c3fd03ff43032303f40f3d33cf4033d33f04c03d30cf4ccfd
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c30f30f3cc3cc30f3f030c30c0cc303c0c3303ccc0f3f3203cc83f32cc00c3f03
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffc3fffcf3fc0cff333fc33ff303ff3f3f003ff303f0ff0f3fc3cccff30ff
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 20611155437
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f3f0fc0c3f3f03c303f330fccc0f033f0ccfc3f030000c0f03000fc0f03c
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04c03d30004fffcffff000c10fff00ffc33ff0f3fc0cff333fcfcff33ffc
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccb3003cc0c8cffd0c0c8033230ff4f0fdfc3f430fd03cf4c0fdcc3f40ffd
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffcfffc33ff303ff30ffccffcf03ffc0fc3fc30330c33c3cc0fc00ff
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 20611155457
noncomputable def c299tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc0c3f330fc3c3f333f0000c003f00cfc0c0fc
noncomputable def c299tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffc03ff0cffc0fff0f3fc30ff033fcccff3f3fc
noncomputable def c299tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c299tlll c299tllr
noncomputable def c299tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d300f7303d3c0f400c1ffff0c001f00040fc1
noncomputable def c299tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff7f0fd30ff730fd03cf4c0fd0c3f4f0fd
noncomputable def c299tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c299tlrl c299tlrr
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c299tll c299tlr
noncomputable def c299trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032cfff4fffdffff4cffd3cff7f3fd03ff43ffd
noncomputable def c299trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33c00ff0030c30c0f323c0cbf03200ccb3003
noncomputable def c299trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c299trll c299trlr
noncomputable def c299trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff303fc30ffcc3fff03f0ff0f303f3c0fc00ff
noncomputable def c299trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffff3ff0cfff33ff3cffc3fff
noncomputable def c299trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c299trrl c299trrr
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c299t⟩
theorem c299tlll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlll.values = true := by
  decide +kernel
theorem c299tllr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tllr.values = true := by
  decide +kernel
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c299tlll c299tllr (by decide +kernel) c299tlll_closed c299tllr_closed
theorem c299tlrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrl.values = true := by
  decide +kernel
theorem c299tlrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlrr.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c299tlrl c299tlrr (by decide +kernel) c299tlrl_closed c299tlrr_closed
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trll.values = true := by
  decide +kernel
theorem c299trlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trlr.values = true := by
  decide +kernel
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c299trll c299trlr (by decide +kernel) c299trll_closed c299trlr_closed
theorem c299trrl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrl.values = true := by
  decide +kernel
theorem c299trrr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trrr.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c299trrl c299trrr (by decide +kernel) c299trrl_closed c299trrr_closed
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 20611155497
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff0c3fc03ff333f0000c003f00cfc0c0fc
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff4033d003040fc1300f40f3d
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c30c30330c0f320c0cb303200ccb3003
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30ffcc0fc00ff303fc33ff
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 20611155537
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc0ffc33ff0303f333f0000c003f00cfc00ff0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd00cf40f3d303f40fc133ff0c00100304c03d
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3cc00c30c30330c033233ff43032cc0c80f32
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30ffcc0fc00ff303fc33ff
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 20611155577
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc303f003fc30ff00ff00ffc033f0000c003f0ccfc33ff0
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd0c0c803fd30ff40ffd00cf40f3d003040fc1300f4c0fd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc3cc00c30c30330c0ff20ffc833f200cc80f32ccfcb3ff2
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff33ff03ffccfff0c3ff30ffcc0fc00ff303fc33ff
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 20611155597
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30004c3fc03ff0cffcccfc0c0fc000c003f00cfc003fc
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff40f3d03f04c03d00cf4c0fd
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c33c3ccf0c0fc3cc00c30c3cc0c8033203cc80cc3
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fff0cfff33ff0fffc30ffcc0fc00ff303ff30ff
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21910355217
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c1330700100c303030c3301
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f433d3f0403dc0f733d
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc38c033c0cf3230c8332ccc830e
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff0ff33fcf3f330cfc330fc0ff
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21942355217
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c304cf000c00f0c3c3001
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f433d3f0403dc0f733d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccf8c033c0cf3230c8332ccc833e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff0ff33fcf3f330cfc330fc0ff
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23190355217
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33073c1cc040c1c3073303cc0c3000c30300cc3001
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb3fd30c833203f70fdc0f433dccf43fd
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3cf38c033c0c0cec33830ecfc8ff2cc383ce
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30fcf3f0f0f3c33f0c0ff
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23222355217
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1c00730103043f0cfc30f000c00f033c0ff0
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3320ff73fd30cb33d03f703d3f0403d0cf70fd
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0c0c30ffb3fe300f33e03f8ff20fcb3f20cfb0fe
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffcc3f3cff3c3330c3c33f0c0ff
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 198243217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c332003830e0fc00c100c033003c03c1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 201443217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc800e0c380c100c00010c04032
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 207843217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300c3800030030c0332000c000c1000c8000e
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 230251237
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303f03fc000c3cc00f000c0c300cc0cf0
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc803e0cf80cd0f300c10f043cd
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 230251257
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3303cc3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c300c833200f830d03343c10c040c100343cd
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 230251457
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33e0330c300d00f340332003f000c1000c0c0300c3c030c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 230259217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf803203343cd0cc800d0c040c133c003030c0f30000430d
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 230267237
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe0330c03cd00cc8033e0c03000c1000c0c0300c3c030c1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 230267297
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c80332c0f3700cd00f34c3cdc0304300c0030430f0000c03030cc3c000cd
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3330c3cc30330cc0033030f0cc3003fb033e30cfb003e30cc8003e00cfb00fe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 230267497
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccbc3cdf00c803cdc0337c0cdc0f3700c10c0f000c10c3c000300c0c33030cc3c000cd
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcc3c330fccc33c30f00fe3c00c0cc3f0cf8033ec0cfb003ef0cc8003ef00f800fe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 2790275217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34000d003340001000c030300c3c000c1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0cc30003c000300cc8003e00cf800c3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 4070275217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0030c003e00cf80cc3000c800cd00f3430f0000c03030003040332
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 5350275217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0330c000f0000c003e00cf800c3000c800cd00f3430f0000c03030003040332
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 7910275217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cf833200f80c30334cf0030433000c0c303cc03cd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 9190275217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343010304cf000c0c303cc0001
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c33e00c833200f80c3
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 10470275217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f0cf833200f80c30f340c10334f3000c0c3033c0032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 15590275217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230f37003200f3400cdc033703cdc030430010030430f0000c03030cc3c0300d
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ff3330c0cc3c330c3cc33000f033e30cfb003e30cc8003e00cf8c0c3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 16870275217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fcc03f003fc033e0c0fb303e0330f3032cc33403cd0030400303c0c030f00c3340332
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 18150275217
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc0304c0cdf033730f0000c330300c3c000c1
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ec0cc8c332f0ccbc03230f37c3cd300c80332
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33c00c30c33c30fc33e00cfb033e30cf83003
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc303f003fcfcc33330fccc30f30f003f
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c327M : Machine 4 := unpackMachine4 20710275217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10fc0ff003040f000c0c303cc0cf0
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc33e0f3433200f80c3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21990275217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c10f04cf000c0c303cc0ff0
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc0c30cc803e0cf803f
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 230291217
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c33203343cd00f8cf03fc033000c0c303cc00c1
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 230299217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc83cd00c803e0304ff00c04f3000c0c3033c00cd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 230307217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80c30f3433200f8ff00304f3000c0c3033c00cd
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 230315277
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c803f200f34c03200cc830cc0030430f0000c33030cc030c0cd
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf0c0fc3cc30c0cc30cf0f330303c0c03fe00cf8c0fe0cc0c30c3
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 230339217
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3df307f010304c3df3c3f3033c3c3000c0c303cc3c01
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80c30cf8c3ef0f8f3e0cc8ffdfff7cfd03f4cfd0ff403e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 230347237
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c100ff7f00c00304f0c13c3c3f0f0000c3c0300c3c0f00c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0330ff33e0c3f8f0fe00cf8333e3cff7f3fd00cc8f33e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 230347297
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1cc3c0f00c00307f030000c030303c0c030f0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003200ff703fdf0ff4f0fdc03f430fdcc3f7f0fd
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33efc0f8033ec0cf8303ec0ccbc332c00f8f03e
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30fccc33f30c0cc3cc3fbc003f030f0cc3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 230347337
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdfc30c0cf0300c1f3c3f3033c3c3000c0c303cc000c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe030ff3e0cf8f3e33f803e30fbffd0ff4ffd0ccbc3e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 230347457
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3040fdfc07f3cf0040c1f3c3f3033c3c3000c0c303cc3c3c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f80c3fcf833e3cf8cfe30f833200f8ffdf3f43fdfff7c3e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 230347497
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fdf03f430fdcc3f430f03c0f0f030000c33030fc0c000c1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30c0cc30c3fbf0033c30cf03efc0fbc03ef00c80332cc0f8033e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 230347537
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfcf0f3f3c33f03fc
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efff433200f83fd03f4cfdf3f4ffd
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cffefff8cfe0cf8f3efcfbcfe
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2790355217
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d0030700c1000f730f0000c330300c3c0c001
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303320c0cb303200cc8c3fd303f403fdc0ff4c032
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3cc00c30c3cc30cc33e300f8033ec0cf83003
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfc033cc0cf0c33f300f3330c3cc3cf30c00cf
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 4070355217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0330f300f0c30cc03e00cfb30c3300c8c0fd00ff430f0000c33030003040332
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 5350355217
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f700c1003f730f0000c030300c3c000c1
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb033230ccb0032c0ff4c3fd000c80332
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c00c3c030f000300cfb033e30cf8c003
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c300f0c33f3cc3c330cccc30f30cc00f
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 9190355217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200cf4c0fd00ff400c1000c330300c3c0c03d
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c0cc3cc03c30c3300f8033ecc00f30c3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 10470355217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cccf030c03e0cf8c0f0ff40c103f4f3000c0c3033c0332
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 11750355217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8cf000c0c303cc00c1
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f0cf8003030cc0f
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15590355217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3c3f7f0fd0c3f4f03df03f730fdfc00430f03c004f030000c33030fc0c000c1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c0fff03f0330cf0c3fc30f303f00cf8f03efc0f8303e00ccbc03ecc0fbf003
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 16870355217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbf0fd00ff400c1000c3f0300c3c0f0fd
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fc0cc33c0fbf03e00cfbf03f
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 18150355217
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e00ff7c03200cc800c1000c330300c3c3c0fd
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff303f3c0fff0c33c00ff0033c30c0cc3
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 21990355217
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfccff030c03e0cf8c3f0ff40c103f4f3000c0c3033c0332
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 230371217
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc80fd0ff403e03043f03fc0f3000c0c3033c03c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 230379217
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c33203f43fd00f8ff00304f3000c0c3033c03c1
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 230387437
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3f3c30f3c3c3cf0cfc
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c352tll c352tlr
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fffe030c3fe0cf80fe3ff83f2fff43320ff40fd33f7cfd3ff403e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 230387457
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc1f0f7f010307cc13ff3ffcfcf0cfcf3f3c01
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83320fc803e0ff4ffd03f4cfdf3f7ffd
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 230395277
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c0fd00ff4c032cc03030cc000c330300c3c000c1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30330c33c3ccf0c30c300cf8c0fe00ffb30c3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 233443217
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc803e0cf80c100c0c013c04cc1
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1516643337
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf00f8f3233c833e30c80cc030400c00c03300c30332
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1516643537
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc030403c00c00f00fc033c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2796691217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf00f8f3233c833e30c830d03340c100c03300034332
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 2796771217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f40c100c00f00fc03c1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 7916643217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c33e3fc803e030c3323cc80c100c033030c8cf2
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 9196643217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f80c33cc8c320cc80c100c030100c8cf2
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 14316643337
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0c303fc03e3cc8cf20cf8c3233300c10c300300030c0c3c30332
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 14316643537
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c13cf00fc00c03f030f0cfc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 20716643217
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf8ff200f80c33cc8c320cc80c100c03f00f04cf2
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 21996643217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33e3fc803e030c3323cc83c100c00c130c8cf2
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 239843217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330f30030c30f30c300cc8c03e000c000c1300c8033e
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1539043217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c332030c00f0fc00c100c033003c03c1
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 2819043217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0cc80c3003c0c100c00010c04032
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4102243217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0330c03c300c3c00f2000c000c100cc8000e
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4105443217
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c0cf0f0c30e030c00f03c80320cc830100c0001030400e
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4134259217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1003430d33c000100c0c303cc0301
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c3003c30f00f833e00c833203c80c3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4134267217
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0033c003e0330c03c3003340332000c030300030400f2
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 4134275217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f34cf000c0c303cc00c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c0c303c803e0cf83c3
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 4134291217
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd41637bdf2350580037c8d41601bdf2008d0df2cc0000000006035058000180023401cb30008d3df2cc0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e080040e59a690010f9669a51a80def92d0000000c8051a8000392d46a001be4b51a83def92d
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643673606088) c374tll c374tlr
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x112cd217c004006dd4300112cb750c08d0e598370010019207c08d00038370234f9660dc0000c8740346a037c97991a83df25e60220f965b48088000369200012cd2e880880e596d246a001c97980006697403
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1213328262542) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7cb2396659a3df21be401c9ef78def00de01900018000), (unpackWindows 4 3 5 0x2348d400040000), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643673606088) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1213328262542) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 4134299217
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11a8000058e023401cb106dad0072c4100000190e091a8000392d0000000060350580001800000000c8075a8000392d
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x321d00c16d0e58aeab5b43962baad6800726e20220000da4ada800037ca05a001c9b880040e58aea
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687229425038) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ac393750c004006dd43002c393750ed6d007283700012c56c8c08d000383705b401ca0dedad000383f
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5ad2c56dac00b4b15b6b05ad2c56dac16b0e5885705b401bf50ed6d006fd43002c396215ed6b0e58857
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121114045763) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1074153503) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe5800e401900018000), (unpackWindows 11 3 5 0x16d6ad6d02da02356b5816b0016d6a08d400040000), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687229425038) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121114045763) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1074153503) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 4134307217
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0033c003e0330c03c3003340332000c030300030400f2
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 4134315217
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0003c030f0330c03030030c03c3003c8003200cc800c1000c0303000334003e
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 4134339217
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cf0f3c0f3000c0c30f0c3f30
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3d0307cc130f4f3d
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f200f80320ff4ffdfff4332
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c0c30cf8f3efcf83c3
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4134347217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd003f430fd3c3f7f030000c030303c0c000c1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0330c03c300c3cf03e003c8003e0c0fbf03e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 4134355217
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3040fdc3f4cf000c0c303cc00c1
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf80f2c3cb33200cb0320cc8f32
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c30cfb33e030ccc3
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33f30fc03cc0f0c3cf0f
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 4134395217
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0033c003e0330c03c3003f40332000c030300030400f2
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 4137443217
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f030c03e0cf83c30cc8cc100c8f0100c0c0103040f2
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 14339051237
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303f03fc000c3cc00f000c0c300cc0cf0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cc80c300fc0cd0f300c10f043cd
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 14339051257
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3303cc3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f00c8332030c30d03343c10c040c100343cd
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 14339051377
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00c80cd0f34332033000c0c30f3000c0c3033c00c1
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 14339059217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc03203343cd0cc800d0c040c133c003030c0f30000430d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 14345467217
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0cc3000fc00ce00cc8000e0030c03cd0003400cd0000400300c0c030f0003040032
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 14348667217
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f0030c000e003380cc3000c800cd00f3430f0000c03030003040332
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 14351867217
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0030c380ce0c0c33203343cd33c003030c0f30030400e
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 14358267217
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0c3833200380ce0334cf0030433000c0c303cc03cd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 14361467217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343010304cf000c0c303cc0001
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc30e00c833200380ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 14364667217
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f0c3833200380ce0f340c10334f3000c0c3033c0032
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 14367867217
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc0030c380ce0c0c33203343cd33c003030c0f30030400e
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 14377467217
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c80332c0f34c0cd00f34c3cdc030430010030430f0000c33030cc3c0300d
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cfcc33f300fcccc30f30c033f0330f00fe0c30f003e30cc8003e003fb0cc3
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 14383867217
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03ec0cc8c33230f3403cdc0f3403320c33400c1c030430f0000c0f030cc3c330cd
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cfcc33f0c0fc3cc3cf30c033fc330f30030330f0003c03f800033000cccc3
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 14390267217
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10fc0ff003040f000c0c303cc0cf0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff80c300fc33e0f3433200f80fe
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 14393467217
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c10f04cf000c0c303cc0ff0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0fe0cc803e0cf83fe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 14339075277
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cdc0cb0cdc3040cd0f34c0c3c30f3000c0c3033c00c1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc33f00ff03fccff0c3330f0f2ccc8f32030cfc3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 14339075477
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fc033f00cc80cc3003fcf0320030403cd3c0f000300c3c0303cfc0f3f032
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 14339091217
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc33203343cd030ccf03fc033000c0c303cc00c1
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 14339099217
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc83cd00c80c30304ff00c04f3000c0c3033c00cd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14339107217
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0f34332030cff00304f3000c0c3033c00cd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 14339115277
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cd3033400c1c030400cd0c3c330f0000c03030cc0c0300c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c0303c0c0cc30300ccb0332c0f34c3cd300c8c332
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc30f30c30c30330f0cc30030f00c3c3c0ccf030fc0cc0c3
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff033f30cfc00ffc00fcc03fc0f0cc3c3000fc033f
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 14339115477
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0320030403cd3c0c8f03c000c030f00c0f3f03c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fc033f03c0c0cc300f0c00ff
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 14342339217
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c30f033c333000c303030c0f30
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13fc3c01fc04cc1
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fdf0f4f3dfcf4cfd
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fcf0e303bc0e0c3bf0e
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14348739217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f403fd3c0f4c0fdf03f7f0010030430f0000c330303c007303d
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fc033f3c30c0cc3300fcf00e0c30c300ef00c80332cc03b30c3
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 14351939217
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fd00cc803fd0c3f730fdc0ff400c1c030730f0000c030f0fc004f03d
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cffc33ff330cfcc300cffc0030330c0003f0cc8f00ec000f0cc3
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14361539217
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df307f01030403df0040013004f3000c0c3033c0f01
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33ffc3bc0e3c380c300380320cc8cfdfcf40fd0ff4c0e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14364739217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df304c3df0f7c01fc04f3000c0c3033c00c1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c3bf0e030c00e303803233f43fd0ccbc0e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14367939217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f40c1f307c3df007f3033c3c3000c0c303cc3f01
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfc03ffc380c330fcc0ef0383fd33f7cfd0cc8f0e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 14374339217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3df307f010304c3df3c3f3033c3c3000c0c303cc3c01
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33ffcfbc3e3cf80c30cc8ffdfff7cfd03f4cfd0ff4c3e
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14377539217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf40c1f304c3d33c3c0100c0c303cc3f01
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3efcf80c30cc8c3e03f4cfd0ff7c3e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14383939217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb0332c0ff730fd00ff7c3fd3c0f400c1c030730f0000c030f0fc00430fd
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cffc33fff30fccc33f30c033f0330fc003fc00c00033c0fbf03ec000f0cc3
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14393539217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df304c3df0f7c01fc04f3000c0c3033c00c1
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3efcf80c30cc8c3e33f7cfd0ff7c3e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14348747217
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd0030700c1003f430f0000c03030cc0c330f0
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0ccb003200ff703fd30ff4c032
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c30c3cc30f30ce0c03b300e0c338c0c3
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033fc0cff003f3330c3cc3cf30cc03f
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14351947217
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccb300e00ccb03fd30ff70332303f400c1c030430f0000c33030cc3c003fd
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033f30cfcc03f0f30f3cc300cfc0cc3c330f0003cc33800033000cccc3
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 14364747217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4cf000c0c303cc00c1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fcf0e0038c0e0c38cce
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 14367947217
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3338c0e3c380c30ff40c103f4f3000c0c3033c0332
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14383947217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03ec0ccbc332f0ff403fdc0ff403323c3f400c1c030430f0000c3f030cc3c3f0fd
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cffc33f3c0fcfcc3ff30c033fc330ff0030330f0003cc3f80003f000fccc3
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14393547217
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33f8c3e3cf80c30ff40c103f4f3000c0c3033c0332
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14339155277
noncomputable def c421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33cf03033c0c3cc3f3000c0c30f0c0cf0
noncomputable def c421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdc3040fdc3f43fd
noncomputable def c421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c421tll c421tlr
noncomputable def c421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc300fccc3f30cfc3c3c80c3ccc8f32fccb0c3
noncomputable def c421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffccfcf3f30ffc3f0cfff3f
noncomputable def c421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c421trl c421trr
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tll_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tll.values = true := by
  decide +kernel
theorem c421tlr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tlr.values = true := by
  decide +kernel
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c421tll c421tlr (by decide +kernel) c421tll_closed c421tlr_closed
theorem c421trl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trl.values = true := by
  decide +kernel
theorem c421trr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421trr.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c421trl c421trr (by decide +kernel) c421trl_closed c421trr_closed
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14339155337
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdfc30c0cf0300c1f3c3f3033c3c3000c0c303cc000c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcf3ff0fc33ffcfc0c300ffffd0ff4ffd0cc8c3f
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 14339155477
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc033f00cc80cc30c3fc00c100ff4f03c000c030f0fc0f3f032
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 14339155537
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfcf0f3f3c33f03fc
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff4332030c3fd03f4cfdf3f4ffd
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 14339171217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cc80fd0ff40c303043f03fc0f3000c0c3033c03c1
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 14339179217
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc33203f43fd030cff00304f3000c0c3033c03c1
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14339187237
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x23e39f6db3f0f8e7db6cfda8000d53119a000354c8668000d53008c8003990b432000e6c2d45000050c000000006028a50000180cd14000143330c80039b0
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080000e7dda2fda001cfb951980073ee5866001cfb96d450003629cd14000d8a7f0c8073a7487ec01ce9d008c8073a740000000c8040040073ee5
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1235608877684) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x466001b32fe198006ccbf00013eed00c0040064c9ffda001b32fc08c8e7ddc2fc3239f77091fb0e7ddc2466801b1eaa19a006c7aa87ec39f77080000c87403
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11f80e7dcef87e039f73bd1f84fbbfe787e13eeff9c0040e7dcef023f3eee16ff0fcfbb85b87ec363e14c08c8d8f853fc32363e14c0044fbbfe7
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1235622623315) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4357781637034) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73e807300d801900018000), (unpackWindows 18 3 5 0x3f0f811ffc3204661fb23f686688cd3f6a43f047e10cc11987ed0cd156a280040000), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1235608877684) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1235622623315) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4357781637034) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14339187257
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf73c1c0f40c1c007301c304ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cfc0ff0f0cff2030c03f33c83323ccb3fdc3f43fd30c83f2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 14339187297
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ccb3323cc83fdc3040fdc3f73fd
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3030f0c3330c3033fc8003c00f303
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3f0c03fc0ff33f
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14339187497
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x37dea88004006fbcd00000190e08089806f8dc00000000602716800058c0226000de400000003201
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1037de75c004006499f44e2000dafc0000c874035a10000100dab400004038b56000100c0003ef5403
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1134945108995) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf700de01900018000), (unpackWindows 9 3 5 0x11344e338b62d5b5685a1084200040000), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1134945108995) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 15622243217
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc00e3f043320c38cc13c040c10fc00300cc00f030043c1
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 15625443217
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c3833200380c33304f010304c0100c00010c04032
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 15628651217
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff00c380cc300f0c300d00cc800c1000c0c0300c30400f2
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 15631843217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10cc8f0100c0c01030400e
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 15638243217
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc00e0c380c30304cc100c0c013c04332
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15641443217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc30e0cc800e030c0c13304c0100c00013c04032
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15644643217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f003830e030ccc100c8f0100c0c010304332
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 15647843217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10cc8f0100c0c01030400e
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 15654291217
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc0c013c04f3000c0c300cc0cf0
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cf80c300fc3323f040cd0f3403e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 15654371217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c013c040c133c03f000c0c303cc0ff0
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cf80c300fc3323f040fd0ff403e
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 15657443217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf80c30304cc100c0c013c04332
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 15663843217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf8000300cf8c332300fb033e00cc830c1cc30400c1000c33001c03070332
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033f30cfcc03f0f30f3cc300cfc0cc3c330c30c33000f3003cc30cccc3
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 15670243217
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf833200f80c30f040c13304c0100c00f03c04fc1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 15673443217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf80c30304cc100c0c013c04332
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 15676651217
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff04300d0c3043cc10cf04c3f033fc0c0f0000c0c030333c000c1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc03c300cfc0f3f00cf80f3e0fc340332033c80cc3
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 15679843217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf80c30304cc100c0c013c04332
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 16905451217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc03ff0330c330e0c338033f0ccc8c00d00cc800c1000c300303030430f2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 16905491217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd30cb0c1c03730dc00730100c0c300cc00c1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff3c38cce3cc8cf230380c3
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 16905571217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fdc0f43c1cf0733d0307001cc043f000c0cf03fc30c1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00fcfce030c33f3c38ff23038f3230c833233c8cce
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 16934243297
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f800030c3cb30f20c3f80332c0cc800c1000c0f00cc0307c332
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fff0fff033ff0cfc03fff330cfcc3f000c0cc3c330c033f
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 16934243337
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f00ffc30f20c3f80cc33c03000c1000c0000c0c0300332
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 16934243497
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000c30fe0c3cb30f2cc3f80332c0cc800c1000c0f03cc0307c332
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fffc3ffc0cffc33f00ffcfcc3ff30f0cc3fc00c0cc3f330c033f
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 16934243537
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f043ffc3cff00ffc3fff0f0fc00ff0f03c000c00ff00c3f033fc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0330c033f03cfc30fe0cff833f203cc830f20ffc83ffe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 16934243577
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3f80cc300cfc0332000c0f03c0030430f2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 16937451217
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc03ff0ccf830fe0330cf00d00cc800c1000c3c0303c30430f2
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 710243237
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320c383c10304cc13f04c0c0fc33f003c0030c0c3330c3c0f0c
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 713443237
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f33f04cc10f043323c333f0303333000c3030c3c00c1
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c458M : Machine 4 := unpackMachine4 716643237
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cc3cf33c0ccfcc30c0cc0cf30330cccc33c0f0000c0c0f0c0030f30c
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3c1fcf0433c10030700c1ccf040332
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1999843237
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f3033f0cf33cfcf3fc380f3c3cc3f3
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4559843237
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304330c0c33000c1303c0c00c000c30030300c0300c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf003cc0cf300fcc030e0cf0403320ccc80f0e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 5839843237
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304330c0c33000c1303c0c00c000c30030300c0300c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c0cf300fcc030f00c380f0e0cf0403320ccc800f3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 8399843237
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f572019a95d63fba000000032010000c7eaf80189bf57544c4d4c7e95726a50d8fee80013ab9287009a3f5789000120192873135000050c000000006026a500001800268000e2401898003544
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xc758fd4f0031abc66cc00c0d8fd4f0001721d20c189bfac7aa0000321d20c00c00719b3000178b30980006ae4382000038b3098004eaf1651c4d4c7f58a4004807165100000190e08189806c7aa
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481453097) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x31fd63f4fd5f5788071eb1e363dfd6006cd5c801900018000), (unpackWindows 5 3 5 0x18062789a80048000), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481453097) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 9679843237
noncomputable def c463tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4ca51145144c132940000d1304ca5000d144c132940d145130009500003444000090031141c0000000000c01328a00000300713280000283000093de5941c
noncomputable def c463tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x93de5946400950c3de456006d430f7915871b50c3de4560071330f78a4471328344c50f1c4ca4513143c01c4c00032911c71330f78a44
noncomputable def c463tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497846842496060) c463tlll c463tllr
noncomputable def c463tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71c4cc3e130a400000000c40171328000330a4071330f84c2971329130f85e1c7130cc3ca8401c6cf7965191c71b3de5946471328330f85e1c71344c3ca84
noncomputable def c463tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c30f7967101c6cf7913145c71b3de44c5100000c3de59c400093de44c517132800d13145c4ca0d144c517132914513144001b3de44c51
noncomputable def c463tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38658133073) c463tlrl c463tlrr
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 117002572900) c463tll c463tlr
noncomputable def c463trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c4d144c3ca9c71300330f2a01c4c344c3ca9c7130d130f2a00000344c7098000079131c2671c70c3de59c400000031070200000f7961c08071300330f2a
noncomputable def c463trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c3de5997201c71e44c71b9c71c79131c6e00000f79665c8000079131c6e00070f84c7138071c3e131c4e71c70f84c7138001c79131c6e
noncomputable def c463trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500360553893674) c463trll c463trlr
noncomputable def c463trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71c70c3e14ccc071c3de4533371c70f7914ccc071c30f8533300001e599240c001c0034533371c70f79665c800000c41c90300001e587240c001c3de45333
noncomputable def c463trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c71c79665b7300001e5996dcc001c79665b7301c71e5996dcc071c44c3de4f01c70330f793dc71c0cc3de4f00071130f793dc71c44c3de4f
noncomputable def c463trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120473247311) c463trrl c463trrr
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7817878935922) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7817662010993) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xc3e130f78f7963de4514510d14400d144c3c330f45130344c0033000c40000c0000), (unpackWindows 11 3 6 0x1c71c01c70001c71c6c071b0006dc71301c4dc4ca000240000), c463t⟩
theorem c463tlll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlll.values = true := by
  decide +kernel
theorem c463tllr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tllr.values = true := by
  decide +kernel
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497846842496060) c463tlll c463tllr (by decide +kernel) c463tlll_closed c463tllr_closed
theorem c463tlrl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlrl.values = true := by
  decide +kernel
theorem c463tlrr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlrr.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38658133073) c463tlrl c463tlrr (by decide +kernel) c463tlrl_closed c463tlrr_closed
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 117002572900) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trll.values = true := by
  decide +kernel
theorem c463trlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trlr.values = true := by
  decide +kernel
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500360553893674) c463trll c463trlr (by decide +kernel) c463trll_closed c463trlr_closed
theorem c463trrl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trrl.values = true := by
  decide +kernel
theorem c463trrr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trrr.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120473247311) c463trrl c463trrr (by decide +kernel) c463trrl_closed c463trrr_closed
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7817878935922) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7817662010993) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 10959843237
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f3033f0cf33cfcf3fc380f3c3cc3f3
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14799843237
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3f303ff0ff33cfcf3fc380f3c3cc3f3
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 17359843237
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3030cccc030330cccc33c0f030030c030000c30030303c0300c
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc833323cf040332c0ccb30c10cf04c0c10030700c10c30733c1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f333c383f0ecfc3b330e03c38c30e00c3b030e0cc3b0f0e
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333ff03f330fcc0cff0f3cf3cf3033cf0cf3333cc03f3
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 18639843237
noncomputable def c467tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030c00c0c033300cf00c0c0f0000c30030300c3c0f0
noncomputable def c467tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c10030700c13030430ccccc30f30cfcc3330cc
noncomputable def c467tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c467tlll c467tllr
noncomputable def c467tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccbf3c100ccb03320cf0733c1cc304f0c1fc304f3c1
noncomputable def c467tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ec0c38c30ef0c3bf3320cccb33323ccc8030e
noncomputable def c467tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c467tlrl c467tlrr
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c467tll c467tlr
noncomputable def c467trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc383f0ecfc38ff0ec3c38cf0e3cc3bf30e03c3bcf0e
noncomputable def c467trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccf0f3c03ccc0f3f03cff0f3
noncomputable def c467trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c467trll c467trlr
noncomputable def c467trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f30fcfc3f30ccfc03f3cf3ccfcf3ff3cf03f3
noncomputable def c467trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff0f3ff3cff3f3fcccfffccfc0cffc33ffccff
noncomputable def c467trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c467trrl c467trrr
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c467t⟩
theorem c467tlll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlll.values = true := by
  decide +kernel
theorem c467tllr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tllr.values = true := by
  decide +kernel
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c467tlll c467tllr (by decide +kernel) c467tlll_closed c467tllr_closed
theorem c467tlrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrl.values = true := by
  decide +kernel
theorem c467tlrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrr.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c467tlrl c467tlrr (by decide +kernel) c467tlrl_closed c467tlrr_closed
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trll.values = true := by
  decide +kernel
theorem c467trlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trlr.values = true := by
  decide +kernel
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c467trll c467trlr (by decide +kernel) c467trll_closed c467trlr_closed
theorem c467trrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrl.values = true := by
  decide +kernel
theorem c467trrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrr.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c467trrl c467trrr (by decide +kernel) c467trrl_closed c467trrr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 22479843237
noncomputable def c468tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc303f0c33c0ccf0f33c0c0f0f03c000f0000c30030c03c00cf0
noncomputable def c468tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030c30c33000c30030030c33fc3cff0f0fc00ff0c3fc0000c
noncomputable def c468tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c468tlll c468tllr
noncomputable def c468tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cc303333f0c3fc3000ccc3c30cf0cccc30f30c03c303f0c
noncomputable def c468tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3003ccc0f30c3cc333303ccccc3300cccc33333ccc
noncomputable def c468tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c468tlrl c468tlrr
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c468tll c468tlr
noncomputable def c468trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f0400c1c03043fccc3f30cfcccff30c0c1
noncomputable def c468trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332cccc80332c0cc8c3320ff073fc103f070fc133f04ffc1
noncomputable def c468trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c468trll c468trlr
noncomputable def c468trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33cccf0e0fc3b3f0ecfcc80f0ec3cc8cf320fccb0f0e
noncomputable def c468trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333ff0ff333fcc0cffc0fccc3f30f3cf3cf300fcc0ff3
noncomputable def c468trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c468trrl c468trrr
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c468t⟩
theorem c468tlll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlll.values = true := by
  decide +kernel
theorem c468tllr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tllr.values = true := by
  decide +kernel
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c468tlll c468tllr (by decide +kernel) c468tlll_closed c468tllr_closed
theorem c468tlrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrl.values = true := by
  decide +kernel
theorem c468tlrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrr.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c468tlrl c468tlrr (by decide +kernel) c468tlrl_closed c468tlrr_closed
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trll.values = true := by
  decide +kernel
theorem c468trlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trlr.values = true := by
  decide +kernel
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c468trll c468trlr (by decide +kernel) c468trll_closed c468trlr_closed
theorem c468trrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrl.values = true := by
  decide +kernel
theorem c468trrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrr.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c468trrl c468trrr (by decide +kernel) c468trrl_closed c468trrr_closed
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23759843237
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcecf38fcefc3b30e3c383ceffcb3f23fcbf32ccc8f320fc830e
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 25039843237
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13f33fccc307ccc0f330ccfc300cc33333cc
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf0e0c3b30efc3b3323ccbfc1cf04fc10ccbf32
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 726243237
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 729443237
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3f040c133040323c333f0303333000c3030c3c0001
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 732643237
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8cc13f043323c333f0303333000c3030c3c00c1
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 735851237
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f000300f0c3c03f00cc333000c303030c0f30
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0cd0cc830e33043c10c30f0c0304fc1
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 735859237
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c073f03030f0cccc0f3000c303030c30f0
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0320cc830e003430d33043c13f040cd
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 735867237
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc3323304fc1033400e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 735891237
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3cc30f0cfc033000c303030c3330
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0cd0304cc13f04332
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 735899237
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc830e00cc0cd0304cc13f04032
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 735907237
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0cd0304cc13f04332
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 735915237
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030cf0cfc0ff0ccc0f3000c303030c30f0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30e00cc33303343cd0304cc13f04332
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 735931237
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0fd0304cc13f04332
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 735971237
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c303030c0f30
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc830e00ccfc10304cc10f040fd
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 735979237
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0fd33043c13f04332
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 742251237
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0c0fc33f03fc00f0c3c033000c3030ccc0cf0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03ccfc10f343320304cc13c300cc0f303c1
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 742259237
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c04ff03030f0cc3c0cf000c3030ccc33f0
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cc3cd00c8332003430d33043c13f040cd
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 742291237
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0cfc333000c30300cc30f0
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc13c300c133043cd
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 742299237
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0ff030330f000c3030ccc0cf0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf83cd0304cc13f04032
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 742307237
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320cf8fc10304cc10f34c0ccfc0ff0c3c0030c0c333033c0f0c
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 742315237
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e0ccc3cd0304cc13f04332
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 742331237
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30c30333330cc0030330c3cc3333f03cfc3c0f0000c0c0f00cfc3f3f0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdccf04f3c1fcf0400c1c0304f3cc0cf3333ccfcf3033c1
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf8cf3e30ccbc33203cfbfffd00ccb3ffdf3ff43ffd3fff70332
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccff3e0fcfb3f3effcf8ccf3
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 742339237
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c333000c3030f0c3f30
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307f010304f0c3fc3ff03033c01
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c491tll c491tlr
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e0cc8c3e0cf8ffdf3f43fdfcf4fc1ff07c3d33f7ffd
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 742371237
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc33f03fc30f000c3030ccc0cf0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc10304cc10f043fd
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 742379237
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc10304cc10f043fd
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 742387237
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb52201b2cf291b00039b0003601ce6c2d4d80739b0026c000e6400048064b1c000000006014a50000180a2940001430004ce79b1c
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa294000d8a531b0e73a648c6c39ce99000000032014da801cd53236a007354c4c6339e6cf2318ce79b3cb514000d53009b0e73a64
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41018694460) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8da839b37180000e6cda6b51401b1ea936a0e6cdc68da839cf3b40000064382b52201cd9640000e73ced4da839cf3b40004e79382
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c633cbe36c004cf2f8db02633cbe36d318cf2f8db00013c9d20d36a0d8f8ab4c6d39e5f4a31b4e797d20000321d20e36a0d8f8ab
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41689782226) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x139e4739807300d801900018000), (unpackWindows 13 3 5 0x46364c6c04da36a26d4b52318c53188131b51545280048000), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41018694460) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41689782226) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 742395237
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1348806cb3c8d2201b2cf000d80739b04d3601ce6c234d80739b0026c000e6400048064b1c000000006014a50000180a294000143291b00039b0
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa294000d8a53188e73a648c6239ce99000000032018c6801cd5300048e73a648d14000d53009a007354c4c6801cd5300988e73a64
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324192118092) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2345006c7aa026839b37180000064382000039b3699345006c7aa026839cf3b531a0e73ced4d2201cd9663488073659000039cf3b631a0e73ced
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6339e634c004ce798d3026339e634d318ce798d30268363e2ad31a0d8f8ab8c6839b37180000c87483000139e520e31a0d8f8ab
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312664505798) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739807300d801900018000), (unpackWindows 13 3 5 0x46344c6804d2348a6918c6298c4098c68a4d1545280048000), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324192118092) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312664505798) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 745443237
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8428643237
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333f0303333000c30300cc30f0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23304fc10cc8ff2
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 9708643237
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0c070f000c3030ccc33f0
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23f040320cc8ff2
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 21228643237
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0c0c3c330f000c3030ccc03f0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf20f04fc10cc8ff2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 22508643237
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c330f000c3030ccc33f0
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf20f04fc10cc8ff2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2031843237
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4591843237
noncomputable def c502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0030f00cfc030c0f0000c30030f00c3c0f0
noncomputable def c502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030700c130307f0cc3cc33f30c3c33000c1
noncomputable def c502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c502tlll c502tllr
noncomputable def c502tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0cc8f3c1fc30433c1ccf07f3c1
noncomputable def c502tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfb033e30cfbf3320cccb33323ccc8033e
noncomputable def c502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c502tlrl c502tlrr
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c502tll c502tlr
noncomputable def c502trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8cf3ef3cf80f3ecccf8f33efccfb0f3e
noncomputable def c502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cff0f3033cf30f33fcfbff3e0c3ccf0f3
noncomputable def c502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c502trll c502trlr
noncomputable def c502trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcc33f3ccfccfcf3f33cc3cf3cf3cffcf3
noncomputable def c502trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33f3ccf3f33fcccf0333f0ccf3333c3ccf
noncomputable def c502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c502trrl c502trrr
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c502t⟩
theorem c502tlll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlll.values = true := by
  decide +kernel
theorem c502tllr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tllr.values = true := by
  decide +kernel
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c502tlll c502tllr (by decide +kernel) c502tlll_closed c502tllr_closed
theorem c502tlrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrl.values = true := by
  decide +kernel
theorem c502tlrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrr.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c502tlrl c502tlrr (by decide +kernel) c502tlrl_closed c502tlrr_closed
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trll.values = true := by
  decide +kernel
theorem c502trlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trlr.values = true := by
  decide +kernel
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c502trll c502trlr (by decide +kernel) c502trll_closed c502trlr_closed
theorem c502trrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrl.values = true := by
  decide +kernel
theorem c502trrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrr.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c502trrl c502trrr (by decide +kernel) c502trrl_closed c502trrr_closed
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 5871843237
noncomputable def c503tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc033c00c0c030f00cf00c0c0f0000c30030300c3c0f0
noncomputable def c503tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c10030700c130304f0ccccc30f30cfcc33f0cc
noncomputable def c503tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c503tlll c503tllr
noncomputable def c503tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccbf3c100ccb03320cf0733c1cc304f0c1fc304f3c1
noncomputable def c503tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ec0cf8c33ef0cfbf3320cccb33323ccc8033e
noncomputable def c503tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c503tlrl c503tlrr
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c503tll c503tlr
noncomputable def c503trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf83f3ecfcf8ff3ec3cf8cf3e3ccfbf33e03cfbcf3e
noncomputable def c503trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccf0f3c03cc30f3cc3cff0f3
noncomputable def c503trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c503trll c503trlr
noncomputable def c503trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f3cfcff3f300c3c33f3cf3ccfcf3ff3cf33f3
noncomputable def c503trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccff0c3c0ccfc333fcccf
noncomputable def c503trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c503trrl c503trrr
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c503t⟩
theorem c503tlll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlll.values = true := by
  decide +kernel
theorem c503tllr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tllr.values = true := by
  decide +kernel
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c503tlll c503tllr (by decide +kernel) c503tlll_closed c503tllr_closed
theorem c503tlrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrl.values = true := by
  decide +kernel
theorem c503tlrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrr.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c503tlrl c503tlrr (by decide +kernel) c503tlrl_closed c503tlrr_closed
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trll.values = true := by
  decide +kernel
theorem c503trlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trlr.values = true := by
  decide +kernel
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c503trll c503trlr (by decide +kernel) c503trll_closed c503trlr_closed
theorem c503trrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrl.values = true := by
  decide +kernel
theorem c503trrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrr.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c503trrl c503trrr (by decide +kernel) c503trrl_closed c503trrr_closed
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 8431843237
noncomputable def c504tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f030fc3ccf0c33c0ccf000fc0c0f0f03c000f0000c30030c03c00cf0
noncomputable def c504tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33330c00c33030cf0c30000cc0030cff003fc30ff0f3fc3c00c
noncomputable def c504tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c504tlll c504tllr
noncomputable def c504tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c333f0cc0033300ccf03303f0ccfc330f0cfcc300f0cf3c33ff0c
noncomputable def c504tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f33cfcc3cf33f3cc03f3003ccc0f30fcccc3333ccccff333c3cc
noncomputable def c504tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c504tlrl c504tlrr
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c504tll c504tlr
noncomputable def c504trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f04f3c10cf0733c1fcf0403c1c0f0700c1fff3000c1f0307c3c1
noncomputable def c504trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccbcf323cccbf33203cc80332c0cc8ffc10ff073fc1fff07c332
noncomputable def c504trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c504trll c504trlr
noncomputable def c504trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33ccfcf3ffcf80cf3c33cc3f3ecfcfb0f3effcc80f3ef3cf8ff3e
noncomputable def c504trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccffffcc3ccfcf33c3ff3cffccf3f30cfcf33f3fcfccfff3
noncomputable def c504trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c504trrl c504trrr
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fcc00), c504t⟩
theorem c504tlll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlll.values = true := by
  decide +kernel
theorem c504tllr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tllr.values = true := by
  decide +kernel
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c504tlll c504tllr (by decide +kernel) c504tlll_closed c504tllr_closed
theorem c504tlrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrl.values = true := by
  decide +kernel
theorem c504tlrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrr.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c504tlrl c504tlrr (by decide +kernel) c504tlrl_closed c504tlrr_closed
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trll.values = true := by
  decide +kernel
theorem c504trlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trlr.values = true := by
  decide +kernel
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c504trll c504trlr (by decide +kernel) c504trll_closed c504trlr_closed
theorem c504trrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrl.values = true := by
  decide +kernel
theorem c504trrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrr.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c504trrl c504trrr (by decide +kernel) c504trrl_closed c504trrr_closed
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 10991843237
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14831843237
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff303ff0ff33cfcf3fcf80f3c3ccff3
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 17391843237
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c10cf07c0c13c33000c13c307c00cfc033c030000c30030303c0330c
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc33f3fc3cc0cf30f3fff33e03cf8333e3cccbf3323ccf8f0f3
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 18671843237
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0403323c30400c1f0307f0c10cc33c00cfc033c030000c30030303c0f0cc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcfffccfc33f33ccfc3cfffc3cc0f3e3c3ccf33efccc8333efccf80cf3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c509M : Machine 4 := unpackMachine4 21231843237
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63c01b2cf2b8f006cb3cac6c01ce6c31eb00039b0046c01ce6c3758806cb3c00120192c73755000050c026c000e642aa50000180000000006014a50000180aa940001432b1b00039b0
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa94000d8a77550003629dd70363fdd2bbab1fdc6c0030363fdd000000032010000c7f71b01ba807354caeea01cd5301ba800354cdd6239b2cf3755000354caeea000d5301bab1fdc6c
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296826684) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x139b37181bace6cdc606ea39b37181ba806c7aaaeea01b1eaabba8e6cdc6000039b369b7588e7365900000190e0ab8f0073659dd6201cd96418f0073659002239cd967755006c7aa
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eb363e38ebbacd8f8e3dd76363fb5f75d8e73ab30036363fb5c0004d8f8e3dd7601ceacebba8d8f8ab003601ceacc0000c87483003039b1feb75c0e6c7fa06ea363e2ac00d8e73ab3
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005082947014) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ce601cc6c78e6c00d801900018000), (unpackWindows 14 3 5 0x2b8f031edd76006f75c0018aeea0dd77588011dd5555280048000), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296826684) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005082947014) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23791843237
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffecff8ffefcfb33e3cf83feffcb3f23fcbf32ccc8f320fc833e
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 25071843237
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13f33fccc307ccc0f330ccfc300cc33333cc
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf3e0cfb33efcfb3323ccbfc1cf04fc10ccbf32
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 758243237
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e0f040c13304fc130330f0cfc333000c303003c0f0c
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 761443237
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c515M : Machine 4 := unpackMachine4 8444643237
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330c33c30c00cc3fc0cff030c3303f0c33c0ccf0c03c00030c00c00330303c0c3f0
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0cf300fcc0cf20ccc83f3203cf83fc10cf04cfc1033043ccc00304c0c130f040332
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 9724643237
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c30cf0c3cc0cf30c03c0cc30c0cc0c030000c30030c30c0c330
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c33c30cc0c0f030c30c33fc0c00cc0fc0c3f0c3fc0300c
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c133f04ccc10f304c3c100304c0c10c3303ccc00c0430c1
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30333c0f3e003cc0cf30fcc80cf2030c803320ccc8033e
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c518M : Machine 4 := unpackMachine4 21244643237
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0ccf000fc0c0f0000c30030c03c30cf0
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330cf0c0fc30c30cc3fc0cff030030330c
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c518tll c518tlr
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0cf300fcc0cf203cc83f3203cf8033233f043fc10cf0400c130304c3c103f043332
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 22524643237
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330cf0c0fc30c30c33fc0c00c0cc30c3f0333c303f0303c00030c00c300f0c33c30ff0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0cf300fcc0cf203cc83f3203cf8033233f043fc130f0400c13030403c10cf043332
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 767843237
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1987043257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c00430c00c000c3030f0c
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc3203070c100c8332
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 3267051257
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc043f000c033003c0c0c
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f3203cc30d0f073c10034c32
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 3267067257
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb30d00cb00dc30400d0c3730133330013c300303033c0cfc300c1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfcfcfcf30fcc0cfc3cc0f203ccf320ccb332fcc8cf3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 3267091257
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc830d30c8f32c3073010304f0c00c0c0cc00400d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 3267099257
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320c340320ccb0c1cc040c100040303030f0cc00400d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 3267171257
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3073010304f0c00c00f03033001
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc32cf0403d0cf4332
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 3267179257
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc833d30c8f32c3073010304f0c00c0c0cc00403d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 4550243257
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc043f000c033003c0c0c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003830e03cc3320f073c130c8f32
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 4553443257
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304301cc0400100c0c0c3c33001
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30e03ccf3200c8c320cc800e
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4566243257
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00383323cc830ec3073010304f0c00c0c0cc004c32
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 4569443257
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c30e03ccf3230c8332003b0c1cc040c100040303030f0cc004032
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4572643257
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c380f33cc8c320cc800ec3073010304f0c00c0c0cc004032
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 4585443257
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0700100c0c0c3c30c01
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf323304c320cc803e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 4588643257
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304f0c00c0c0cf033f0c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cf2f3c8f32f0c8332cccbf32
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f80f3c3ccf3e30f833eccf80fe
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 4598243257
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3073010304f0c00c00f03033001
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf32cf04c320cc803e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 4601443257
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f83323cc833ec3073010304f0c00c0c0cc004c32
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 4607843257
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f83323cc833ec3073010304f0c00c0c0cc004c32
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 5827051257
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c33f0cf03000c303030c0fc00f033c033000c0c303cc0ff0
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0343c103070c1cf070010c04fcc33303cc0007301
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8033cccbc320cc8f32c0cb3cd00cb0cdcc340cd0f34c32
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf0c3f30fc33c3f3003ccf303cf0f3f3cf00f
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 5827091257
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c103070c1c004ccc3f333013030cf03fc033000c0c303cc0f0c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f03cc0330ccc3f30ccb3cd30cb0cdcc340cd0f34f32
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 5827099257
noncomputable def c540tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x90d87147c6964400d34d81a5910d34d3606964534d34d8000090031141c0000000000c01a591000003006964400002831a5910000d360
noncomputable def c540tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1a85361c51f000214d87147c69685361c51f1a6a10d87147c69684361c51f006a10d87147c59a84361c51f000094d87147c
noncomputable def c540tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 141960877180) c540tllll c540tlllr
noncomputable def c540tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x166960034d84559a5800036115a6960000d84501a5800d3611402540000ce1169a85361c51f1644a00000401000000003100406960000d845
noncomputable def c540tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6966800d87165a6964d34d8450006800d8716406964d34d84501a5834d3611566960d34d84569a5834d3611566964d34d845
noncomputable def c540tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464638155479109) c540tllrl c540tllrr
noncomputable def c540tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394317953176700) c540tlll c540tllr
noncomputable def c540tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a59a4d361c5959a6834d87165a69a0d361c590006934d87165a59a0d361c5959a6800d87165a69a00361c590006834d87164069a0d361c59
noncomputable def c540tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x215034d839c5a85400360e710095034d839c4085400360e7159a6934d87165a69a4d361c590095000d839c5685400360e71
noncomputable def c540tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7259790122073) c540tlrll c540tlrlr
noncomputable def c540tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2400ce354800000031070269644000434a968544d360e716a15034d839c402544d360e710215134d839c5a8544d360e71
noncomputable def c540tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69685360e354800094d838d5200085360e354966a10d838d5200084360e3549a5a10d838d5201a84360e3549a6a10d838d52
noncomputable def c540tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38881430866) c540tlrrl c540tlrrr
noncomputable def c540tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 396185184898673) c540tlrl c540tlrr
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7258498276441) c540tll c540tlr
noncomputable def c540trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x69a0d871f6a69a58361c7da8001a0d871f6a69668361c7da806960d871f6a59a85360e3549a6a14d838d5200000361c7da966960d871f6a
noncomputable def c540trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1a69361c7da8001a4d871f6a69669361c7da966964d871f6a69a68361c7da800004d871f6a01a59361c7da9a6964d871f6a
noncomputable def c540trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394286814666602) c540trlll c540trllr
noncomputable def c540trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6800ce58dc000060e35a2769668000458dd66960000111369a69361c7da800000c41c90300001871f240c00000ce35a27
noncomputable def c540trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x59a69360e58dda59a4d83963701a69360e58dda69a0d83963769668360e58dc069a0d83963759a68360e58dc001a4d839637
noncomputable def c540trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111895877175) c540trlrl c540trlrr
noncomputable def c540trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 394287888408426) c540trll c540trlr
noncomputable def c540trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x166964d36113b59a5834d844eda6960d36113b01a5934d844eda6960036113b01a58000344ec06960036113b59a5800d844ec06960d36113b
noncomputable def c540trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69871f856c069a61c7e15b59a69871f856c001a61c7e15b01a58010d691d669600435a4769a58010d691da59a61c7e15b
noncomputable def c540trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464639447404859) c540trrll c540trrlr
noncomputable def c540trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69871f85ac069a61c7e16b59a69871f85ac001a61c7e16b01a59871f85ad669661c7e16b69a59871f85ada59a61c7e16b
noncomputable def c540trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a69838d6a1c069a60e35a8759a69838d6a1c001a60e35a8701a59838d6a1d669660e35a8769a59838d6a1da59a60e35a87
noncomputable def c540trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1625512583) c540trrrl c540trrrr
noncomputable def c540trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1640489323) c540trrl c540trrr
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464656632354359) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7289859968338) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1361c0d87134d80d36000d84d34c34d30034d360e0d83800ce0031000040000c0000), (unpackWindows 16 3 6 0x69a8566a101a85a5a100085a69a59a68069a69668001a69a59669601a59a591000240000), c540t⟩
theorem c540tllll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllll.values = true := by
  decide +kernel
theorem c540tlllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlllr.values = true := by
  decide +kernel
theorem c540tlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 141960877180) c540tllll c540tlllr (by decide +kernel) c540tllll_closed c540tlllr_closed
theorem c540tllrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrl.values = true := by
  decide +kernel
theorem c540tllrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllrr.values = true := by
  decide +kernel
theorem c540tllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464638155479109) c540tllrl c540tllrr (by decide +kernel) c540tllrl_closed c540tllrr_closed
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394317953176700) c540tlll c540tllr (by decide +kernel) c540tlll_closed c540tllr_closed
theorem c540tlrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrll.values = true := by
  decide +kernel
theorem c540tlrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrlr.values = true := by
  decide +kernel
theorem c540tlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7259790122073) c540tlrll c540tlrlr (by decide +kernel) c540tlrll_closed c540tlrlr_closed
theorem c540tlrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrl.values = true := by
  decide +kernel
theorem c540tlrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrrr.values = true := by
  decide +kernel
theorem c540tlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38881430866) c540tlrrl c540tlrrr (by decide +kernel) c540tlrrl_closed c540tlrrr_closed
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 396185184898673) c540tlrl c540tlrr (by decide +kernel) c540tlrl_closed c540tlrr_closed
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7258498276441) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trlll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlll.values = true := by
  decide +kernel
theorem c540trllr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trllr.values = true := by
  decide +kernel
theorem c540trll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394286814666602) c540trlll c540trllr (by decide +kernel) c540trlll_closed c540trllr_closed
theorem c540trlrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrl.values = true := by
  decide +kernel
theorem c540trlrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlrr.values = true := by
  decide +kernel
theorem c540trlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111895877175) c540trlrl c540trlrr (by decide +kernel) c540trlrl_closed c540trlrr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 394287888408426) c540trll c540trlr (by decide +kernel) c540trll_closed c540trlr_closed
theorem c540trrll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrll.values = true := by
  decide +kernel
theorem c540trrlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrlr.values = true := by
  decide +kernel
theorem c540trrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464639447404859) c540trrll c540trrlr (by decide +kernel) c540trrll_closed c540trrlr_closed
theorem c540trrrl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrl.values = true := by
  decide +kernel
theorem c540trrrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrrr.values = true := by
  decide +kernel
theorem c540trrr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1625512583) c540trrrl c540trrrr (by decide +kernel) c540trrrl_closed c540trrrr_closed
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1640489323) c540trrl c540trrr (by decide +kernel) c540trrl_closed c540trrr_closed
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464656632354359) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7289859968338) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 5827107257
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3073c1cc04fccc0040c13c30ff03030f3000c0c3033c0ccc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c0cf0fcc33303cc00f3cc8c320cc83cd03370cdcf34033
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 5827171257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f073013f330010304f0c3fc0c0c33c003030c0f300fc0ccc
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f03cc0330ccc3f30ccb3fd30cb0fdccf40fd0ff4f32
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 5827187257
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f703dccf70c1c00730103073c1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c543tll c543tlr
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c3f30ccc0f3003cff233c83f20cc83fdcff4c323cc8033
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8387043257
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c332c304c323ccb001cc04c0c00c03303c300c1
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 9667043257
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc803230c8f320304301cc04f0c00c0c0cc0070c1
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10947043257
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30c83323ccb3010304f0c00c0c0cc0070c1
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12227051257
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3010007001033030c3c303cc00303f03fc00f000c033033c0c0c
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f30cc803230c8f32033400d0c343c103070c1cf043cd
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 12227091257
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc04ff000c033033c0c0c
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043cd30c8f32
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 12227099257
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04c0c00c0cf03fc0f0c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc833303ccc32cf043cd00c8332
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 12227107257
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001cc04c0c00c0cf03fc0f0c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043cd30c8f32
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 12227171257
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c33001cc04ff000c0cf00fc0c0c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc833303ccc320f073c10ff4332
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 12227179257
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304c0c00c0cf03fc0f0c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc332cf043fd30c8f32
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 12227187257
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f733dc30730103073c13f30f0c3330ff000c0cf03033001
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f33fc83330fccf3233c8c320ff73fd0cc83f2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 14787043257
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30c83323ccb3010304f0c00c0c0cc0070c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 16067067257
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33013333cccc004f0c00c0c0cf033f0c
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c37f0d00cbc0dc30700d303730d
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303cb0f203ccf32f0c8332cccbf32
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcff3f3cc3f3cfcfff3
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 16067091257
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04f0c00c000c3030001
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc323034f0d00c8332
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 16067099257
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307301030400100c0c0c3c33001
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc323034f0d00c8332
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 16067171257
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0730103070c13c300cc00c00f03033001
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8f3203ccf3d00f4c3d0cf4c32
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 16067179257
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c0c0c3c33301
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc3230f4f3d03f4332
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 17350243257
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c13030f0cc0070f00fc333000c303003c33f0
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff303830e3c38c320ccb3c133043c13f04f32
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17353443257
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17366243257
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c004301cc04f0c00c000c3030001
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf3200c8c320cc8c0e
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 17372643257
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf0e03cc00e0cc8f32303803203070c1c0040303030f0ccc04c32
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 17375843257
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03cc03f30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 17385443257
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c0c3c33c01
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03ccf32f304c320cc8c3e
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 17388643257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccb3010304f0c00c0c0cc0070c1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcfffcfbcfe30fbc3e3cf80f3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17407843257
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30f83323cc8f3ec3073010304f0c00c0c0cc004c32
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 18627051257
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c33ff0f3c03f0fcc0030f0c033003c000c
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dcf0400dc30730103043c1c007fcc00043ccc333ccccf30301
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8c3200cb032f0c8fcd0f373cd333730d03370cdf337fcd
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfffcffc3f3cfc0ffffcccf3f3cc0f3f0cff33c3ccc3f
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 18627091257
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dcc370c10f073c1c007301fc33cccff300c1
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c8332cf34fcdc334ccdf337fcd
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0ffffccc3ffccc0f3f3cfc3f
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 18627099257
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ce7080409a00037110000000c807778f39c9f0bc540000804000639c201dde33c727c0004f384a1cdde23c727c3778800050c00000000603778800018000120192873778e39c9f0
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xde39ce5dddf78e7397400df278e5d003601e397777d8078e5dddf7c9e3976fbbe393c4506efce4f116fbb8003c450269ce71c441bb8003c4506ef8e4f116fbbf393c45
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41443510033) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdde20011aa8004806e6d200000190e081bbf39ce6dbeefce739b40007384382beef3c739b40004f1ce6d06ef3c739b41bb8f1ce6dddf7ce739740000f1ce6dbeee3c739b4000739ce6d
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bb808ddc7beee023771c1bbe39c8bb0037ce3aedc1bb80038bb06efce722ec00071cdda7ddf60012edefbb80008930000321d20c00070874830000373769c00d806ebb7
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329129170) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3745107549) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ce731ce4f1c1e39c9e003c7393c727ce38037738400c800100018000), (unpackWindows 7 3 5 0x1bbec00ddf7706efbbc40048000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41443510033) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329129170) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3745107549) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18627171257
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cffc0c0cf033cf00fc3f3000c3c3033c0ff0
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dccf70c10f073c1c0073010f30fccff300c1
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320ccb3fd3ff7cfdc3f4cfd0ff7ffd
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0ffffccc3ffccc0f3f3cfc3f
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 21187043257
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c83c1cf043320307001cc04c0c00c03f03c330c1
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 22467043257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0ccb3c130c8f32c3073010304f0c00c0c0cc0043c1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 23747051257
noncomputable def c574tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0a006c82c7c1e01b20b2907806c82c4c2801b20b0004cd7381c00000000600004806481c0012c5ce071307806c82c
noncomputable def c574tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1f35ce0b290a317382c4c1f35ce0b130a317382c4c1ec5ce0b1f07b17382ca41ec5ce0b1f0a317382c
noncomputable def c574tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820183345196) c574tlll c574tllr
noncomputable def c574tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x260362e9360f800036318520000d8c400000032014c2935ce0b1f0a4d7382ca42935ce0b00980003611
noncomputable def c574tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1201b17080003173382000135cce0a1482e6ba4d8520362e9340982e6ba4d83e0b9ae9340000064382
noncomputable def c574tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265609452109) c574tlrl c574tlrr
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819593025580) c574tll c574tlr
noncomputable def c574trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1ec5cd708004b1735c24c1ec5cd709f0a006c5c27c1e01b170a907806c5c24c2801b170a90a006c5c2
noncomputable def c574trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2935cd709f07cd735c2a41f35cd708004cd735c24c28c5cd709f0a31735c2a428c5cd709307cd735c2
noncomputable def c574trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819563664834) c574trll c574trlr
noncomputable def c574trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520362e6fc0980d8b9bf83e0362e6fc0000d8b9a7a42935cd7080000c874830000b99d20c0002e6b9a7
noncomputable def c574trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520b9adf4c0982e6b7d383e0b9adf4e0f80d8b7d383e0b9ae6fe1482e6b9bf0260362df4e1480d8b7d3
noncomputable def c574trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40850864575) c574trrl c574trrr
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133069346242) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307683767746) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae6c5cc0362e6b1b1601900018000), (unpackWindows 11 3 5 0x14851f0a2614852107c0098520f7c1e983c0048000), c574t⟩
theorem c574tlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlll.values = true := by
  decide +kernel
theorem c574tllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllr.values = true := by
  decide +kernel
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820183345196) c574tlll c574tllr (by decide +kernel) c574tlll_closed c574tllr_closed
theorem c574tlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrl.values = true := by
  decide +kernel
theorem c574tlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrr.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265609452109) c574tlrl c574tlrr (by decide +kernel) c574tlrl_closed c574tlrr_closed
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819593025580) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trll.values = true := by
  decide +kernel
theorem c574trlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlr.values = true := by
  decide +kernel
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819563664834) c574trll c574trlr (by decide +kernel) c574trll_closed c574trlr_closed
theorem c574trrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrl.values = true := by
  decide +kernel
theorem c574trrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrr.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40850864575) c574trrl c574trrr (by decide +kernel) c574trrl_closed c574trrr_closed
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133069346242) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307683767746) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 23747059257
noncomputable def c575tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc522c5de4f3148806c93c4ca2c5de4f2328b17793c001375de471328806c93c00000000600004806491c0012c5de472328806c93c
noncomputable def c575tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc530c5de8b714c006ca2d4cb0c5de8b632c3177a2d0264000d84532c006ca2d8ca375de4f3148dd7793c0000000c80632c006ca2d
noncomputable def c575tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316639701308) c575tlll c575tllr
noncomputable def c575tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9628362f1740990d8bc5d9464362f1769190d8bc5da464000d8c658a00036318cb175de8b714c5d77a2d9464000d8c698a0003631
noncomputable def c575tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ca201b17280003177382000175dce08004806c5ca9628bbaf17698a2eebc5d0264bbaf1765192eebc5da464bbaf1740000064382
noncomputable def c575tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854556843101) c575tlrl c575tlrr
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317579225645) c575tll c575tlr
noncomputable def c575trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4cb001b1f49328dd775ca8ca375dd72b148dd775ca8ca2c5dd72b148b1775cac52201b1728004b1775ca4ca2c5dd728004dd775ca
noncomputable def c575trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x362ee9f14c5d777d20000321d20c0002ee7483c530c5ddf4932c5d777d2c53001b1f4932c31777d28cb0c5ddf4a32c5d777d2
noncomputable def c575trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416993290194) c575trll c575trlr
noncomputable def c575trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa628bbaef1e5192eebbc7a464bbaef1e58a2eebbc79628362ef1e98a0d8bbc70264362ef1e5190d8bbc7a464362ef1c0992eebbc7
noncomputable def c575trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a2eef8e39464bbbe38e9192eef8e39628bbbe38e98a0d8f8e39464363e38e9190d8f8e39628363e38c0992eef8e3
noncomputable def c575trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41084844259) c575trrl c575trrr
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49200039) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416053765578) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaeec5dc0362eeb1b1601900018000), (unpackWindows 13 3 5 0x62988cb0996298a4b14a46528c809962918ca299440048000), c575t⟩
theorem c575tlll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlll.values = true := by
  decide +kernel
theorem c575tllr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tllr.values = true := by
  decide +kernel
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316639701308) c575tlll c575tllr (by decide +kernel) c575tlll_closed c575tllr_closed
theorem c575tlrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrl.values = true := by
  decide +kernel
theorem c575tlrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrr.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854556843101) c575tlrl c575tlrr (by decide +kernel) c575tlrl_closed c575tlrr_closed
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317579225645) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trll.values = true := by
  decide +kernel
theorem c575trlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trlr.values = true := by
  decide +kernel
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416993290194) c575trll c575trlr (by decide +kernel) c575trll_closed c575trlr_closed
theorem c575trrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrl.values = true := by
  decide +kernel
theorem c575trrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrr.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41084844259) c575trrl c575trrr (by decide +kernel) c575trrl_closed c575trrr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49200039) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416053765578) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 23747075257
noncomputable def c576tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25144011d6971145100475a5c45a64000d6971969900035a5c00944011d6970000900311a1c0002443e16871a895000003000000000000c01a889000003006a25400002830000948f85a1c
noncomputable def c576tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145148f85a5c6514523e16971945110f85a5c6994443e16970945148f85a5c65144349d6970945110f85a5c00944349d697094510d275a5c45144349d6971145110f85a5c
noncomputable def c576tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 444550594648668) c576tlll c576tllr
noncomputable def c576tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145a000122752516800d289d516a20000de5565a8800037954945a0001227545a880003789596a20000de25895280000100400000000c4010096800034845a65a00002235
noncomputable def c576tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x900348f6a45a88000d5de80000003107020000123e11c09a89500010f2a00968348f8a15145a0d23e28500968010f8a15145a0043e28565168010f8a15945a0d23e285
noncomputable def c576tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 303851759772277) c576tlrl c576tlrr
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464343023508060) c576tll c576tlr
noncomputable def c576trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6516843e15e29a65a10f8578a65168349d5e28945a10f8578a4516843e15e28025a0d27578a25168349d5e29145a0047578a00968011d5e28945a0047578a65168011d5e29145a0d27578a
noncomputable def c576trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x116a20000d54b45a88010f855d16a200011d3f25a8800d274fd16a200349d3f45a880000544c00000d23e127000003107240c00003e11c9036a2780000343c96a200011d3f
noncomputable def c576trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097505581315) c576trll c576trlr
noncomputable def c576trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1145149d5d16b65145275745ac000949d5d16b00945275745ac945149d5d16b45144475745ad945111d5d16b00024475745ac025111d5d16b25144475745ada65111d5d16b
noncomputable def c576trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1945a00d5d98b699680357662d96993e15d16b251680357662d145a00d5d98b65144f85745ada6513e15d16b00944f85745ac94513e15d16b45144f85745ad16993e15d16b
noncomputable def c576trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464343038021995) c576trrl c576trrr
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097510027607) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 447097505798010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x48f8443e10d274011d00348348f0043c000d0031000040000c0000), (unpackWindows 17 3 6 0x196a245a89a65a65169145a25168025a65a6516996a255a651651451451251440251000240000), c576t⟩
theorem c576tlll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlll.values = true := by
  decide +kernel
theorem c576tllr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tllr.values = true := by
  decide +kernel
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 444550594648668) c576tlll c576tllr (by decide +kernel) c576tlll_closed c576tllr_closed
theorem c576tlrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrl.values = true := by
  decide +kernel
theorem c576tlrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlrr.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 303851759772277) c576tlrl c576tlrr (by decide +kernel) c576tlrl_closed c576tlrr_closed
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464343023508060) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trll.values = true := by
  decide +kernel
theorem c576trlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trlr.values = true := by
  decide +kernel
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097505581315) c576trll c576trlr (by decide +kernel) c576trll_closed c576trlr_closed
theorem c576trrl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrl.values = true := by
  decide +kernel
theorem c576trrr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trrr.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464343038021995) c576trrl c576trrr (by decide +kernel) c576trrl_closed c576trrr_closed
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097510027607) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 447097505798010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 23747091257
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13f33001cc04c0c3c3033000c0c303cc0ccc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3cc83f203cf3cd30c80cdc03730dc334332
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c578M : Machine 4 := unpackMachine4 23747107257
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0730103070c13330fcc00c0c0c3c33001
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f203cc3f330c8332cc370cdcf34f32
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 23747115257
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3073c1cc04fccc0040c13c33ff03033f3000c3c30f3c0ccc
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fcc33f3ccc3f230cc0f33cc8c320ccb3cdc334ccd3f340f2
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 23747131257
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33330ccc3333ccccf3c3300c000c33030cc3c0330c
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f4c03d30cf4c0fd00304c0c10ff333fcc30004ccc1
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc803f20cfcb33f200cc8333233ff43032cc0cb3332
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff03ffc00ffcffc80cf303fccc0ff
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 23747171257
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f073013f330010304c0c3c303f000c0cf03fc0ccc
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3cc83f203cf3fd30cb0fdc0f733d0ff4332
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 23747187257
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f733d03070c1cf04fccc004f0c00c0c0c3333301
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcff203cc3f33cc8cf2cff4c320cc83f2
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25027051257
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303cc0330f0cfc30cccf03000c30300f000c03300fc030c
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30dcc3400d0f073c1c0373010307001ff300010c070c1
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf320ccb332fccb03230cb3cdc3343cd00cbc32
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25027067257
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f333f0cc0f3333ccc0c33330cc000c3300c0cc30f0cc
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8c30df0c37003233304c00d3000400c130307c00d
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcfc0f3033cc03f3c03cb0cf200cc83332cccc8c0f3
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ffc0ff033fcccfffcfcc00ff0cfcf33f33cfccc0ff
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 25027091257
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13333001cc04c0c00c0c300cc0f0c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80f30fccc32c03730d0334332
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 25027171257
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13f33001cc04c0c3c303f000c0cf03fc0ccc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff0cc8f3203cc3fdcff733dcf0703dc3f4c32
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 5830243277
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0304c0c1fc333f30c3c33000c1ccc33f00c0cc30300c000c300303c030f30c
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003800f3303c8f332fcccbc0f20ccc8c332f0cc80332300cbc032c0ccb3332
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f33f3cc3cf3cf3cffcf3333cc0cf3c33ccf0f30c3cf30f3fc3cfccf3
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc30f0333f030ffcfcc030f30c3f0ccf
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 8390243277
noncomputable def c588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x93cd7035130000060d71a240093c0003513000090031141c0000000000c00f50a0000030000001835c0c0000097031141c
noncomputable def c588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d429160d7dc0f51660d7d1603d428360d7dc0f5167d1451603d45800d14580f5160d1451603d45914514580f51635f45160
noncomputable def c588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269474838139232) c588tlll c588tllr
noncomputable def c588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf51835f60a403d40000d82924f50000360a400000000c4010003c360d5210000f458354840003df60d5210000035c0c401
noncomputable def c588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x24f51f451616493d44514585900f51f451616493d40d14585900f5000d1616493d40034585900f503451616403d445145859
noncomputable def c588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162540367108137) c588tlrl c588tlrr
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269425404239728) c588tll c588tlr
noncomputable def c588trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf5000d858d802540000d31200950d7034c4893d400000a0e24f50d7d1616400000031070200001c0c41c0893d460d70a0e
noncomputable def c588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d14583548000f0d160d520093c34583548000f00360d5200f51145858d803d47d16163600f50d7d858d8024f00360d52
noncomputable def c588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4209287501366) c588trll c588trlr
noncomputable def c588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3107240c001a4583617200069f60d85c8024f35f60d520003df4583548024f7d160d520003cd7d83548001a0d836172
noncomputable def c588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x183613dac00090034cf5300025c0d33d4c00007d835c3f00024360d70fc000045835c3f00025160d70fc00097d835c3f
noncomputable def c588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 226712639) c588trrl c588trrr
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2539484745042) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4209973155929) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x60d7d835c35f61f45845160345800360d7d17d14514510d14400d17d835160d0d835c0c400310d7030000c0000), (unpackWindows 6 3 6 0x24f5003d40093c000f000240000), c588t⟩
theorem c588tlll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlll.values = true := by
  decide +kernel
theorem c588tllr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tllr.values = true := by
  decide +kernel
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269474838139232) c588tlll c588tllr (by decide +kernel) c588tlll_closed c588tllr_closed
theorem c588tlrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrl.values = true := by
  decide +kernel
theorem c588tlrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrr.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162540367108137) c588tlrl c588tlrr (by decide +kernel) c588tlrl_closed c588tlrr_closed
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269425404239728) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trll.values = true := by
  decide +kernel
theorem c588trlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trlr.values = true := by
  decide +kernel
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4209287501366) c588trll c588trlr (by decide +kernel) c588trll_closed c588trlr_closed
theorem c588trrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrl.values = true := by
  decide +kernel
theorem c588trrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrr.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 226712639) c588trrl c588trrr (by decide +kernel) c588trrl_closed c588trrr_closed
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2539484745042) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4209973155929) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 18630243277
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fcccbc0c1f00c803320cc30f0cc000c30030fc03000c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff33f0f3fcfcff033cc33f3f0038f0f3fc3ccf33f
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c591M : Machine 4 := unpackMachine4 713443277
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc33f33c3ccc0f2f003bf0f3f00cb000100304330c000c3f00c3c3300332
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 719851277
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330330cccc33f30c0c030f00c000c0303000033f00c
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332300cbc03200ccb00cd0030700c1003340032
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c03cc30f3cc3cf0033303cbc0f2f003800f3
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 719859277
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ccfc330330cccc33f30ccc030f00c000c030300c033f00c
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb0032300cbc0320033700cd0030700c1000340032
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf00f3f03cc30f3f003b0033f0cc8c0f2f03c800f3
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3f33ccfcf3fc3cc0cf3c33cffcf3
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 719867277
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ccbc332c033700c1003340332fc333f30c3c330330c000c03030ccc3000c1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccfcf3ff3cf33f3c33cf0033033cfc00ef03c8000e000cfccf3
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 719891277
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5623e6dd8400000643828e18000f896bea807c56c0000000c8040988f9b761f562000f172b1c007cdb00262000f1300048064c1c000000006030c480001804c7001f36c13ea807c56c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d5f0f9babb001201ce38ebea80778ab0000321d20d3ea80778ab027c3e6eaeebeaf36ef46f554000efc8004f36ef46ac70000183809c00039924fabcdbbd1a3860000483
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313186252302) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f3601900018000), (unpackWindows 11 3 5 0x1eaf809f56384c715f553eafab102631c300048000), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313186252302) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 719907277
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc800cd0030700c1c0337f30c3c330330c000c03030ccc33f0cc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f33f3cffcf3ccfcc0cf3c33cfc00e303cbc0f2c00cfccf3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 719931277
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc0cc33330cfcc30f00c000c030300c033f00c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccbc03200ccb00fd0030700c1003f4c032
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30f33c3cf0033303cbc0f2f003830f3
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcffcf3c33cfccf33f3cc33f3
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 719939277
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c007f30c3c333f0cc0cc33330c000c03030cc0c0f30c
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332303f7c0fd00cc800fdc0304303dcc0f700fd
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0033300cc0cf3f0038300ef0cc8c0f2f03cb300e
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3f33cc3cf3cf3cffcf3
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 719947277
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3cc33f30c3c330330c000c03030cc0c3330c
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c0fdc030400fdc03f7c0fd
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3300cc0cf3c33cf300ef03cbc00e0c03b0033
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcffcf30f3cf3cf33f3cc33f3
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 719995277
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccfcc3030cccc333330c000c030300cc30f30c
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2c0cc8c332f0ccb00fd0030700c1003f40332
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3333cfccf30f3cc0cf33003bc00ec00cf0cf3
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccc3f3ff3cc03f3c0fcfc3f3
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 726251277
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cdcc334f0cd00304330c3c33030cd3c033c00ccc033f030000c0f03030033f00c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f3fc3cf30f33c3cc0cf3f03cfc00e303cc0332300cbc032303c830f3
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 726259277
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003430cdc000400c130037f00c0cc33f030000c0f0303c030f0cc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30cfcc30f33c3cff0f300cc8c0f2fc334c032f00cbc00e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 726267277
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3300c10337c0c3c33c3000c0c303033f0c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf00e0c3b0f20ccb332003b30e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 726291277
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdf333f0c33300c10c30c0cf033c3000c0c300cc0f0c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf303cccf30fcf0f2c03b332c0c833203cb30e
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 726299277
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d0c040c13037ccc3c33f0c303003030c3c30f030001
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cf00ecc38cf3cccb0320ccbccd0334ccd00cb0f2
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 726307277
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3340320337ccc0304ccd3c30c0cf033c3000c0c300033f0c
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fc380f3f3cc30ecc3b0f20ccb332c038f0e
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 726331277
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7f0cf3300c13033c0c00c0c30f0c0f0c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c3cb00ec0c8332cccb30e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 726339277
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0c30f0c0c0c
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3dfc040c1f307c3d
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303b0f2c038332f3f4032c0cb332
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3cc38f0efc38cf3
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 726347277
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f403203f7ccc0304cfd3c30c0cf033c3000c0c300033f0c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff0e03cfcf3cc38c0ef03b0f20ccb332c038f0e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 726371277
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc03f0303033000c0c30f0c0f30
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f04fccfc33ccc0f33fcc
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b3f2c03b332f3f70320ccb0f2
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3383cecf38cf3
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 726379277
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f40c1f333fcc0f04f0c3033c0c3cc003030c3c30fcc3f0c
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f3c33b3ce33cf00ec3cb3f20cc8ffdfff7032cccb30e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 726387277
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0c0cf03033000c0c30f0c0f30
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03040fd33f4fccfc30cccf333fcc
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cecfcb00ecc3b0f20ccb33203c83f2
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3cf38fceff38cf3
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 729451277
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3333000c30300cc0c0c
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034cc13007c010307cc1
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e303b0f2c0c8332ccc800e
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3cc38f0efc38cf3
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 729459277
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12fa000050e7be80000e080000064382025e002994400000032010000a67349400d014cb710012a65a9312f7800aa44025e05329100048064a1c00000000601ef78000a1c025e000e911ef78000a64
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4bde0065f4def780197d3025e0545f4def780077d3001201c5f4c004a9917d30000cb4d20c00029969ea0000321d20c004814ce3e7be800032a92fa000a8b2026805323692f780077d3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339074706) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14cb014c001401900018000), (unpackWindows 5 3 5 0x3def4bde04bc0048000), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339074706) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 729467277
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 729491277
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0304c01f00400df330f0cfc30c0c00c000cf030001
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf30e03cfcf3303800ec03b332c0c8332c3cbc0e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 729499277
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 729507277
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 729515277
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd00334f0cc3c00400c10cfc03ff0000c030300c3c0330c
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc033303ccc0cf3f0038300e03f340332303c80033
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 729531277
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c01f33000130040c1
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b332c3cb03233f7cfd00c8332
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3303bc0ecc38cf3
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 729539277
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3dfc07c013c040c10007f0cf333c0c00c0c0c3c30c01
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf30e03cfcf3303800ec03b332c0c8332c3cbc0e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 729571277
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc300cc3333c0c00c00f03030f0c
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f4f010004c01f007f01
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecfc800ec03b33200cb0320ccb0f2
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3ce0c3b30ec3380f3
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 729579277
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf007fcc0004c013c33f0c00c0c0cf033ccc
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f403dfc040c10f04c3d
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0f2cfc800ec0c83323ff7ffd00cb332
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3cef03b30ec3380f3
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 729587277
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013333ccc0004f0c00c0c0cf033f0c
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3d0c040c100f7c3d
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0ef03b0f20ccb33203c800e
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3333bcce03cfcf3
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 729595277
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x190e092fa000050e025e002994400000032010000a66b295efa0000382025e05329712f7800aa447bde00029700048064a1c00000000601ef78000a1c025e000e910004a99a964
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f780177d37bde005df4c00480717d34bde001df4def780077d3025e0545f4c0000c874830000cd6520c004814cd3e7be80002ea92fa000a8b202640532fa8004a9977cb
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339074706) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14cd014c001401900018000), (unpackWindows 5 3 5 0x3def4bde04bc0048000), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339074706) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 8412643277
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332c0cbccc0304c32fc3030c3c30c0c00c0330f030ccc
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff30fccff3033c0f333cf00e03cb0f2cc3bcf3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 21212643277
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333c0c00c03f03030f0c
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb032ff300c10f04c32
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b00efccb0f2cfcb30e
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcff303cccf3f3cfff3
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 735859277
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400c1f0034f0cd0cc30f0cc000c3f030fc0330001
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3cff0f3033ccf03300cc8c0f2f003bf033
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 735891277
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3370320304cccf330ccd3c33c0c0c33f3000c3c303033f0c
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf303cccf30fcf30e30cf0f2ccc80f2c03bc33
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 735899277
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0d030400df037ccc3c33f0c3030030f0c3f30f030001
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303ccc33f0cccf3c03b332c3cb032f3340320ccb30e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 735971277
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c30ff0ffc0c0c33c3cf000c3c30fcc03f0
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fdff300c1f3303cc3f303c1
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b30e033b0cec3cb3f2c0c8332cccb00e
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33ccff3330cfc330ccc0f3
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 735979277
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdff300c10f07cfd
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b30ec33b3f20ccb332c3cb00e
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 742259277
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330330cccc33f30ccc030f00c000c330300c033f00c
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb0032300cbc032c0037c0cd0000400c1c03040032
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cfc0f30c3cf30f3f00f800f3f0cc8c0f2f03cb00f3
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 742291277
noncomputable def c634tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3f3300fcc33f300ccc33330000c3303000cc0f330
noncomputable def c634tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cccc30030c30c33c30ccc030f00ccf3c333f0cffc3f00c
noncomputable def c634tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c634tlll c634tllr
noncomputable def c634tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcccff333f0cc0f3333ccc0c33330ccfcc303f0ccfc30f0cc
noncomputable def c634tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccd0f337c0cd03334cccd003040cc13cf333fcc3ff30c0cd
noncomputable def c634tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c634tlrl c634tlrr
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c634tll c634tlr
noncomputable def c634trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c8c032f00c80332f0f34cfcd3f337fccd30f37cfcd
noncomputable def c634trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ef0cf8cff2300fbc03e333cbccf2f03c80cf2c33c8c3f2
noncomputable def c634trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c634trll c634trlr
noncomputable def c634trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc3fe33ffbcffe333fbccfef3cf8c0fef03f8c3fe
noncomputable def c634trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f33cfcff3f330fcfc3f3fc3cc0cf300fcc33f3
noncomputable def c634trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c634trrl c634trrr
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c634t⟩
theorem c634tlll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlll.values = true := by
  decide +kernel
theorem c634tllr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tllr.values = true := by
  decide +kernel
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c634tlll c634tllr (by decide +kernel) c634tlll_closed c634tllr_closed
theorem c634tlrl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlrl.values = true := by
  decide +kernel
theorem c634tlrr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlrr.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c634tlrl c634tlrr (by decide +kernel) c634tlrl_closed c634tlrr_closed
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trll.values = true := by
  decide +kernel
theorem c634trlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trlr.values = true := by
  decide +kernel
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c634trll c634trlr (by decide +kernel) c634trll_closed c634trlr_closed
theorem c634trrl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trrl.values = true := by
  decide +kernel
theorem c634trrr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trrr.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c634trrl c634trrr (by decide +kernel) c634trrl_closed c634trrr_closed
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 742299277
noncomputable def c635tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c635tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cfcc0ff303ccc3f3300fcc3ff30
noncomputable def c635tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c635tllll c635tlllr
noncomputable def c635tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33fc0c0cc33330c0f0333c0ccc030f00cfc030fc0c
noncomputable def c635tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccc3c333f0cccf333ff0c0fc333f0c3fc3330cc
noncomputable def c635tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c635tllrl c635tllrr
noncomputable def c635tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c635tlll c635tllr
noncomputable def c635tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00400010c0073001cff30ffccccf30f3ccfcf33ffcc
noncomputable def c635tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc043301ccc04f3013f007fc01030043c01cf0040301
noncomputable def c635tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c635tlrll c635tlrlr
noncomputable def c635tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c037c00d0c037300d00304000dcfc04ff01ffc04c00d
noncomputable def c635tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d3f037fc0d00c343c0d03034cc0df30373c0d
noncomputable def c635tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c635tlrrl c635tlrrr
noncomputable def c635tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c635tlrl c635tlrr
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c635tll c635tlr
noncomputable def c635trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337c0cd0c33730cdfcc3400cd0cc37330d3cc34c0cd
noncomputable def c635trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f37fccd30f37c3cd0f3373ccd03334cccdf3334fccd
noncomputable def c635trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c635trlll c635trllr
noncomputable def c635trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8033230ccbc332030c8cc32000c8c032f00cbcc32
noncomputable def c635trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ef0fc8cff2f3fcbccf2303cbc0f2333c8c3f2
noncomputable def c635trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c635trlrl c635trlrr
noncomputable def c635trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c635trll c635trlr
noncomputable def c635trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f8cc3ef30f83c3e3c0fbf03ef00f8303ecc0f80c3e
noncomputable def c635trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffbc0fe333fbccfe33cfbcf3eff0f8c33ef0cf8c0fe
noncomputable def c635trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c635trrll c635trrlr
noncomputable def c635trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cff0f3033cc3cf30c3cf30f333ffbcffe003ccf0f3
noncomputable def c635trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffccf3f3ff3cc33f3ccfcff3f3
noncomputable def c635trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c635trrrl c635trrrr
noncomputable def c635trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c635trrl c635trrr
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c635t⟩
theorem c635tllll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllll.values = true := by
  decide +kernel
theorem c635tlllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlllr.values = true := by
  decide +kernel
theorem c635tlll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c635tllll c635tlllr (by decide +kernel) c635tllll_closed c635tlllr_closed
theorem c635tllrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllrl.values = true := by
  decide +kernel
theorem c635tllrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllrr.values = true := by
  decide +kernel
theorem c635tllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c635tllrl c635tllrr (by decide +kernel) c635tllrl_closed c635tllrr_closed
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c635tlll c635tllr (by decide +kernel) c635tlll_closed c635tllr_closed
theorem c635tlrll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrll.values = true := by
  decide +kernel
theorem c635tlrlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrlr.values = true := by
  decide +kernel
theorem c635tlrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c635tlrll c635tlrlr (by decide +kernel) c635tlrll_closed c635tlrlr_closed
theorem c635tlrrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrrl.values = true := by
  decide +kernel
theorem c635tlrrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrrr.values = true := by
  decide +kernel
theorem c635tlrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c635tlrrl c635tlrrr (by decide +kernel) c635tlrrl_closed c635tlrrr_closed
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c635tlrl c635tlrr (by decide +kernel) c635tlrl_closed c635tlrr_closed
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trlll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlll.values = true := by
  decide +kernel
theorem c635trllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trllr.values = true := by
  decide +kernel
theorem c635trll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c635trlll c635trllr (by decide +kernel) c635trlll_closed c635trllr_closed
theorem c635trlrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlrl.values = true := by
  decide +kernel
theorem c635trlrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlrr.values = true := by
  decide +kernel
theorem c635trlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c635trlrl c635trlrr (by decide +kernel) c635trlrl_closed c635trlrr_closed
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c635trll c635trlr (by decide +kernel) c635trll_closed c635trlr_closed
theorem c635trrll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrll.values = true := by
  decide +kernel
theorem c635trrlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrlr.values = true := by
  decide +kernel
theorem c635trrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c635trrll c635trrlr (by decide +kernel) c635trrll_closed c635trrlr_closed
theorem c635trrrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrrl.values = true := by
  decide +kernel
theorem c635trrrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrrr.values = true := by
  decide +kernel
theorem c635trrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c635trrrl c635trrrr (by decide +kernel) c635trrrl_closed c635trrrr_closed
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c635trrl c635trrr (by decide +kernel) c635trrl_closed c635trrr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 742371277
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c6c000f2d40048f2fec5026201e5f601aa807953c0262000ed30000000320100120192c72b188000b1c55620002c72aaa800050c0000000060236680001808c620002c7000065fdd24
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155880078db001201ce36e31880078db0000321d20eaaa80078abac62001e36c09b0003992d554000eb9800000643828c6c0000e0ab1b00003824c6c0001a3800d0f2faf6
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026114) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01900018000), (unpackWindows 11 3 5 0x6931b0355aaaaaac6b18c6310263aaa80048000), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026114) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 742379277
noncomputable def c637tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc3f3f00ffc333f0000c330300cfc0f3f0
noncomputable def c637tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3303f0ccc333f00cfffc3300c3c030330c
noncomputable def c637tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c637tlll c637tllr
noncomputable def c637tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf0400c13cf333fcc3ff3033c1
noncomputable def c637tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff7c0fd03ff7ffc10ff073fc13ff04c0fd
noncomputable def c637tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c637tlrl c637tlrr
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c637tll c637tlr
noncomputable def c637trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccbc03200ccbfffd0fff73ffd3fff4c032
noncomputable def c637trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8cf3ef3cfbc03e30fc8cff2300f80f3e
noncomputable def c637trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c637trll c637trlr
noncomputable def c637trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffbc3fe33ffbc0fe3fcfbff3e303f8c3fe
noncomputable def c637trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf33f30ffcc0cf3cc3ccf0f3fc3cc33f3
noncomputable def c637trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c637trrl c637trrr
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c637t⟩
theorem c637tlll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlll.values = true := by
  decide +kernel
theorem c637tllr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tllr.values = true := by
  decide +kernel
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c637tlll c637tllr (by decide +kernel) c637tlll_closed c637tllr_closed
theorem c637tlrl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlrl.values = true := by
  decide +kernel
theorem c637tlrr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlrr.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c637tlrl c637tlrr (by decide +kernel) c637tlrl_closed c637tlrr_closed
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trll.values = true := by
  decide +kernel
theorem c637trlr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trlr.values = true := by
  decide +kernel
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c637trll c637trlr (by decide +kernel) c637trll_closed c637trlr_closed
theorem c637trrl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trrl.values = true := by
  decide +kernel
theorem c637trrr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trrr.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c637trrl c637trrr (by decide +kernel) c637trrl_closed c637trrr_closed
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 742395277
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3033ccc0f2f00f833f3f03f7f0cc00304330c000c330303c3300332
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 745443277
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccc0f2f00f80cf3cc00400c1000c0330c3c3300332
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 751851277
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30032300c830cd3c33000c1cc334f00cfc030c00c000c0f030cc030330c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfcff0f3cc3ccf0f3033ccc0f3f03cfc03e00cc8c0f2cc0cc30f3
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 751859277
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc334c03200304c00d0c334330c3c330f00c000c0f030fc0330001
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf0f3fc3cc0cf3cc0cc30f300cc8c0f2f00fb30f3
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 751867277
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3033cc33f3f00f8c0f2300fb3033cc33400c10c334330c000c0f0303c3300332
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 751891277
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdcc330f0cc00307c30c0cc30030c000c0f03030c3030cc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf33f300fccc3f3f0fcfc03ecc0ccc0f2003cb00f2300f80cf3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c645M : Machine 4 := unpackMachine4 751907277
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03200cc800c10c33730cdfc030330c000c0f0303c030f0cc
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf0f3fc3cc0cf3cc0cc30f3f00f8033ef0cfb30f3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 751931277
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3c33000c10c3f7f00c000c0f0303c030330c
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc3cc0cf30cfcf303300cc8c0f2f00f8f0f3
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 751939277
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f400c13c0f7f03d0cc30f0cc000c0f030fc0c3f001
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcf3033fc0cc0cf3f00f8f03efc3f40332303cbf03e
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 751947277
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fd0cc30f0cc000c0f030fc0c000c1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc0cc0cf30cfcff03e303cbc03e3c0fb3033
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 758251277
noncomputable def c649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc303f0c3cfc0cff03ffc0ccf03f3c0f0f0000c0c0f0033c0c3f0
noncomputable def c649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0433cd0030403c10cf04f3cc33f30fccc3c330cccc30f30ffcc
noncomputable def c649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c649tll c649tlr
noncomputable def c649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfb0f3ef00fb033ef0cf8c3f233fc8c0f200cc80f32333cb003e
noncomputable def c649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcf0ffef3ff80cf3f33fb03fec03fbc0fec33fbc3fe
noncomputable def c649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c649trl c649trr
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c649t⟩
theorem c649tll_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tll.values = true := by
  decide +kernel
theorem c649tlr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tlr.values = true := by
  decide +kernel
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c649tll c649tlr (by decide +kernel) c649tll_closed c649tlr_closed
theorem c649trl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trl.values = true := by
  decide +kernel
theorem c649trr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649trr.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c649trl c649trr (by decide +kernel) c649trl_closed c649trr_closed
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 758259277
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ccfc330f30c0cc33330cfcc33300c3c033f0f0000c0f0f00c033f00c
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c800323cf37f3cdc00cbc0cd0cf37000d0030700c13033733cd
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c650tll c650tlr
noncomputable def c650trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f33c3cfc0f3c03ccc0f30c3cfc0f2f00fbc332c0cc8c332303c800f3
noncomputable def c650trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3ff3cc33f3ccfcc3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c650trl c650trr
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650trl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trl.values = true := by
  decide +kernel
theorem c650trr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650trr.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c650trl c650trr (by decide +kernel) c650trl_closed c650trr_closed
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 758267277
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343c10f37fccfc33ccc0307c0cffc0c0c0fc003033c3cf03fc0f0c
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f30ffb3fe33cc0fec0fb33ec3cb0320ccb332cfcb0fe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 758291277
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffc0c0cf033cf000c033033c0ff0
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340c10f34fccfc30cccf333fcc
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f83f2cfc80f2c0c8332cccb0f2
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3c3fb3fe03cfcf3
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 758299277
noncomputable def c653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30ff000c0cf0f3c3ff0
noncomputable def c653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340c1ff300010c0400d
noncomputable def c653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c653tll c653tlr
noncomputable def c653trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f20ccb332c3c80320f34fcdff37032
noncomputable def c653trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccfb0fecff8cf3
noncomputable def c653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c653trl c653trr
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tll_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tll.values = true := by
  decide +kernel
theorem c653tlr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tlr.values = true := by
  decide +kernel
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c653tll c653tlr (by decide +kernel) c653tll_closed c653tlr_closed
theorem c653trl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trl.values = true := by
  decide +kernel
theorem c653trr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653trr.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c653trl c653trr (by decide +kernel) c653trl_closed c653trr_closed
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 758307277
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf033cf000c00f033c0ff0
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343c10f37fcc0330cccf3300c1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f2c0c8332cccb3f2
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 758331277
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd3333ccc0307c0c3c33cf000c0cf03033f0c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c3cb03ec0c8332cccb33e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 758339277
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330c0cf030f0cf3c0ff000c00f033c3ff0
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f43c1ff07c3dfc040c1f333fccf007cc1
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb0f2cfc803ec0c83320ff4ffdfff7332
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3fcfb0fe0cfb33e3cfb3fe
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 758347277
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0303f000c0cf0f3c0ff0
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff7fccf3303cc3f300c1
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c657tll c657tlr
noncomputable def c657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeccf80fec3fb3f20ccb332c3cb03e
noncomputable def c657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfffe0ffb3fe3ff80f3
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trl.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trr.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 758371277
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff030303f000c0cf0f3c0ff0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f04fccfc33ccc0f33fcc
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb3f2c0fb332fff70320ccb0f2
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3f83fecff8cf3
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 758379277
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0f043fdff33f0cf3300c1f033ff03033cf000c0cf03fc0f0c
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe03cfcf3ccfb3f2c0fb332c0c8332c3cb0fe
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 758387277
noncomputable def c660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c0fc0ff000c0cf0f3c3ff0
noncomputable def c660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff7fccf3303cc3f300c1
noncomputable def c660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c660tll c660tlr
noncomputable def c660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0fb33e03f83f20ccb332c3cb3f2
noncomputable def c660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3cff8ffefff8cf3
noncomputable def c660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c660trl c660trr
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tll_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tll.values = true := by
  decide +kernel
theorem c660tlr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tlr.values = true := by
  decide +kernel
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c660tll c660tlr (by decide +kernel) c660tll_closed c660tlr_closed
theorem c660trl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trl.values = true := by
  decide +kernel
theorem c660trr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trr.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c660trl c660trr (by decide +kernel) c660trl_closed c660trr_closed
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 761451277
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3040ccd0330430c13c3043cc13f330f0cc0f330330c000c0030c0c33000c1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cfcc333e30cfbc33e033ccc03ef00f80cf2003c8c0f2333c8033e
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 761459277
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf30cfcfc03e00cc8c0f20ccf8f0c100c34f0cc000c0330c003040ccd
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 761467277
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0c80cd3307cc13337f0cf333c0c00c0c0c3c300c1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf803ecccb0f2c0f8f3e
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 761491277
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd3307ccc0307cc1fc3030c3c30c0c00c0330f030ccc
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cff3e03cfcf3ccfb03e0cf80f20ccb332c3c8f3e
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 761499277
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc07ccc0004f0c00c0c0cf033f0c
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d3307cc10037c0d
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb332c3cb0323337ccd00c8332
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccf8f3efcf8cf3
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 761507277
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0c80cd3307cc13337f0cf333c0c00c0c0c3c300c1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ecccb0f20cfbf3e
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 761515277
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3040ccd3f33000c13c3043ff00cc303cf0000c030f00cfc0f0cc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30cfcc333e00ccc0f33333cbc03e03f340332303cbc33e
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 761531277
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc0c80fd3307cc133f7f0cf333c0c00c0c0c3c300c1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ecccb0f20cfbf3e
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 761539277
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07cccf004f0c00c0c0cf033f0c
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3d3307cc130f4f3d
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c669tll c669tlr
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33cfbf3e33cc33e30fbc3ec3cb0320ccb332c0fb33e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 761547277
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c833233f7cc103f7cfd0307f0cf333c0c00c0c0c3c30cc1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf8c3ec3cb03ef0f8f3e
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 761571277
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc33ccc0f33c0c00c03f03030f0c
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdff040fd33f43c10304cc1f304fc1
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cfb3f20ccb332c3cb03e
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3f83fecff8cf3
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 761579277
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f333fcc0304f0c00c0c0cf033f0c
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fd0f04fc1ff04cfd
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cfb0f2c0c8332cccb3f2
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 761587277
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdff040fdf3043c13f04cfd
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e0fcb3f20ccb332c3cb03e
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fff80f30ffb3fe3ff8cf3
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 761595277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf304fcc10c304f0c1033043ccc3f33030cc000c0330c3c33000c1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc33f3f0cf8333e033cfc03e00cf8ccf200cc8c0f2300f8c33e
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8444643277
noncomputable def c675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8332ff300c1c0cb332
noncomputable def c675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c675tll c675tlr
noncomputable def c675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb33ec3fbff20fcb3f23fcb03e
noncomputable def c675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff333cfcf30fcfff3
noncomputable def c675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c675trl c675trr
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tll_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tll.values = true := by
  decide +kernel
theorem c675tlr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tlr.values = true := by
  decide +kernel
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c675tll c675tlr (by decide +kernel) c675tll_closed c675tlr_closed
theorem c675trl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trl.values = true := by
  decide +kernel
theorem c675trr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675trr.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c675trl c675trr (by decide +kernel) c675trl_closed c675trr_closed
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 21244643277
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc30cccf333c0c00c03f03030f0c
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2cccb0f233cb032ff300c10f04332
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ffb03ecfc8ff2ffcb33e
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcff333cfcf30fcfff3
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 707051297
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033700cd3033700c1fcc3000c100337330ccc030330c0003000300c0c33030c0030f30c
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cfc332c0cc8c332000cc0cf3
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 707059297
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00cbc0cd000cb000d0030700c130337f30cccc30f30ccc0300030cc0c0300c0cc300001
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3c03ccc0f3300cf033230ccbc332003cc0cf3
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 710267297
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc8c0cd0030700c1f0337330c3cc33300c000c330300cc33f30c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cc3cf3333cfccf3cf3cfc0f3033ccc033f0ccb000e303cf0cf3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 713467297
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc80032c00c8c0cd0030700c1f0337f30cccc30f30ccc0300030cc0c0300c0cc300001
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3c03ccc0f3300ccc332f0ccb000e003cc0cf3
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 716667297
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332000c803323033400c1c0307c0cd3cc30330cccc30300c000c33030cc033f30c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03cf00f3303ccc033f0ccb000e003cc0cf3
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 719867297
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccbc0cd00ccb00cdc030400cd30337f30cccc30f30ccc03000300c0c330300cc3000c1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cf000ef0cc8000e000cc0cf3
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 726267297
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33c3030cc33330030c0cc30000c0c030cc0c03c30
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc10c30730c10f307330ccc0333c0c0cc3000c1
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ec00380c0ec3038033230334cccd30f34000e
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf330cccc0f3033ccc03330c3b00cec3338cc33
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 732667297
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800c130337c0cd3c033f00c000c33030cc030330c
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3f00ccc0f300ccb000e300cc30f3
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 735867297
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332c0038c0330cc3000c1000c33030cc030c0cd
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 742267297
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230337c0cd0033400c1c030700cd3cc30330cccc333030000c03030cc033f30c
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3f03ccc033303cc003e30ccbc332c00f80cf3
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 745467297
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323033400c1c0307c0cdfcc33330c3cc33300c000c330300cc303001
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf30f3ccccf3f33cf3cf3033ccc0f3f03cf003ef0cc8003e300cf0cf3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 751867297
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb30cd00ccbc0cdc0304c0cd0c337f30cccc30f30ccc0300030cc0c0f0300cc3000c1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cfccf3c33ccccf30f3cfc0f3cc0ccc0f3300cfc332c00f8c03e0c0cc0cf3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 767867297
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0332c00f8c0330cc3000c1000c33030cc030c0cd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1987075297
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf30ccf33303cff3200cf332cf343323ccb033
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc33cccff33c30fcc3c00f0fcf3f3c03c0cf
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 4547075297
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332000c803323033400c1c0307c0cd3cc30330cccc30300c000c33030cc033f30c
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f3f3cffcf30f3ccccf3f33cf3cf3033ccc0f3f03cc00f3f0cc8c033c03cf0cf3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 10947075297
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800c130337c0cd3c033f00c000c33030cc030330c
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cf0f3fc3cc0cf3303cc30f300cc8c033f00cf30f3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 707091297
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1cc030330cccc303330000c3303000cc33330
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033cc0332303340ccd33334c033
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 716699297
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043301ccc04330c000c33030cc033330c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033cccc0e00ccb033203038c033
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 726299297
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ab3a8ea2e0004f064b1c0012dd12c726ac807a8b84da60001431369e9dc50c000000006026a480001800001a7706000048064b1c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1369ea3a729b4d4000f4940003b8dd254da601e9ca40003b832010013a771b61369bb8dae80000000c80400071ba201
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657702619320) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b0f4ee4e0001c190e08000374438200015d3b89ad355751d650012dae9d66d350f51d65b4d51d475940000064382
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d35574ecf3026dc6ea64ed350f4ecf3b4d51d3b3cc09b0003993b4d4000120c0000c874830001a21d20c09b3b83993
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41682267726) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41726729549) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1a771b5d6a3ae37401eb8dad7518ea23d46ba7474e1e9cee35ba2706400c8ee0c0018000), (unpackWindows 5 3 5 0x1364da769a80048000), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657702619320) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41682267726) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41726729549) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 729499297
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1e01d18a40985193a3d000166588040000003201000146588060f50003a254c1f3a32760004b2c481c4c1e3a32761307800050c00000000601ea4800018000120192071307b2cc9d8
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98519679302616659e4c000588748383d4000120c0000c874830260000de4c0004e8cb260000cb32c9800000643820012c9d1904004d1966410000cb10e080980e8cb3e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40896117309) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5996a32cc9d003a5993a326cb327460e8c658801900018000), (unpackWindows 5 3 5 0x1304c1f07a80048000), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40896117309) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 735899297
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48f0cbe800138c12871348e1979e04d22cbe27800048064a1c000000006022a480001804d220001430004df04a1c
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbe30969150003c250001865f09400032f820100133c32fa0097cf0cbe80000000c8040005f18201
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40683752424) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f0cd2600000190e080005f0438200018c10e08004de786510013865f0f409a32f3c4502697c4f114004e278651
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x138669f4c09a32f889302697c6224c000619a483a454000120c0000c874830001821d20c09a0003893
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41354841414) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325132121641) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17c6197c6278bcf001e30cbdf1365e73c307866304be0801900018000), (unpackWindows 5 3 5 0x1344d2348a80048000), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40683752424) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41354841414) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325132121641) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 742299297
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d3601e1ec000dd9f67b0003787d9ec00048064a1c000000006022a480001804d220001430004bec4a1c
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d2201e18a400061f6201a454000f09400000032014d22fb3e7613488f0f9d84d233c3e76000059f6201
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3689383856) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb10e080004f0fb6d00000190e080003ecfb6d026987cf114004e1f66510012f9e194409a0f0fb6d
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26987da24c09a0003893026967da24c0000c8748300013c3369809a0f0cdc6a454000120c0005887483
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65850790) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41433381957) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e7800f187dacfb61f3b3e73c3c787becf7d8801900018000), (unpackWindows 5 3 5 0x1344d2348a80048000), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3689383856) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65850790) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41433381957) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 745499297
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cc0cf3330f80332030f8c033003043301ccc07300c000c330300cc30c0cd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 751899297
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1327da368d0065f68da3401978e368d04c9f18da340197c6368d000120192470004da8491c00000000601ea480001804c9e00014313278e368d0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x132c8071b3d003238c6cf400046d420193d4000ec953278076629065f68c6360197c6d18d8065e01c63601978e318d8065f18c63600000003201
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2583288625368) c700tll c700tlr
noncomputable def c700trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a8438200016a332980004636a65000168da994000006438200131b51924004da36649003368c6cf409946d1b3d00331b46cf40990e36a65
noncomputable def c700trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc6367b3003368d9ecc00cc6d47b34cb201d9ecc00c8e367b30001421d20c099000379302643b332fa4f500004830000321d20c09946d4793
noncomputable def c700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74239142) c700trl c700trr
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3429047101) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d1b46361c6c01da36a46d1b46318c47188071b50801900018000), (unpackWindows 7 3 5 0x996400c81324c9f27a80048000), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2583288625368) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700trl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trl.values = true := by
  decide +kernel
theorem c700trr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700trr.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74239142) c700trl c700trr (by decide +kernel) c700trl_closed c700trr_closed
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3429047101) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 761499297
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f47b32ca647d1f1b32991327b32ca647d1e3b32991f47c6318d84c9e3b32991327c6cca647d1e01c6360004b32491c7d1e000e361327800050c00000000601ea4800018000120192471f478e318d8
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7d1e38d9945327c636651001396659268fa4631b3d001366659253278e36651a3e838c6cf68fa0071b3d93e838c6cf53278076629000196648064f50003b2593e801c6cf64fa4631b3d
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24f5000048393e8ccb32fa8fa332ccbea3e91b332f809946cccbe93e91b332f8099332ccbe0000ccb329800000643820000cc90e09327e5996514c9f6665945f47d9996517d1f96659440990ecccbe
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93e99665ece8fa65997b393e96665ece4fa46367b3a3e918d9ece8fa59997b393e838d9ece4fa00767b3a3e801d9ecc09959997930001921d20c099000379302659665e4e8fa0e367b3
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13137027) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149570537041) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x19666cccc6361c6c01da3188e3100e2ccb23660ecc664801900018000), (unpackWindows 8 3 5 0xa3e927d00993e8f4c9f27a80048000), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13137027) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149570537041) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1987107297
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3043c1cf043cc3f300cc3c33f0c33300c1
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c702tll c702tlr
noncomputable def c702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf30ccf33303cff3200cf332cf343323ccb033
noncomputable def c702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc33cccff33c30fcc3c00f0fcf3f3c03c0cf
noncomputable def c702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c702trl c702trr
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702trl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trl.values = true := by
  decide +kernel
theorem c702trr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702trr.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c702trl c702trr (by decide +kernel) c702trl_closed c702trr_closed
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 3267107297
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd0f0400d0c040c1c30700d
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303ccf32fccb033f0c833200cb03230cb332
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f0cf333fccfc03f30f33cfcf3cfcc0cf
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
